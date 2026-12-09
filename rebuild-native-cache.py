#!/usr/bin/env python3
"""Build exact Lean import closures and retain checked host-specific object files."""

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import graphlib
import hashlib
import json
import os
import platform
from datetime import datetime, timezone
from pathlib import Path
import re
import subprocess


FLAGS = ("--trust=0", "-DwarningAsError=true", "-DautoImplicit=false")
FOUNDATIONAL_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
TOOLCHAIN = "d024af099ca4bf2c86f649261ebf59565dc8c622"
MATHLIB = "c5ea00351c28e24afc9f0f84379aa41082b1188f"
ROOT = Path(__file__).resolve().parent
PAPERS = {
    "glasby": ("paper/powered_binomial.tex", "38166950fecce8d9afc4cf04ac5b90129f98b7d44bfe3f4750b2544256a2e0af"),
    "stieltjes": ("truncated-stieltjes-peaks/paper/stieltjes_peaks.tex", "3d28ec96da6a3dc3701b6b27aed0050e6058084d29fd538539025fc9b42702ec"),
}
AXIOM_LINE = re.compile(
    r"^'([^'\r\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*$",
    re.M,
)
PRINT_AXIOMS = re.compile(r"^\s*#print\s+axioms\s+([^\s]+)", re.M)


def sha(path):
    h = hashlib.sha256()
    with path.open("rb") as f:
        while block := f.read(1024 * 1024):
            h.update(block)
    return h.hexdigest()


def report_roots(source, output):
    code = re.sub(r"--[^\n]*|/\-.*?\-/", "", source.read_text(encoding="utf-8"), flags=re.S)
    expected = PRINT_AXIOMS.findall(code)
    actual = [
        {"name": name, "axioms": sorted(filter(None, map(str.strip, raw.split(","))))}
        for name, raw in AXIOM_LINE.findall(output)
    ]
    observed = [r["name"] for r in actual]
    if len(expected) != len(actual) or any(
        have != want and not have.endswith("." + want)
        for want, have in zip(expected, observed)
    ):
        raise RuntimeError(f"Axiom inventory incomplete for {source.name}: expected {expected}; got {observed}")
    return actual


def pinned_inputs(packages):
    names = ["bootstrap/lakefile.toml", "bootstrap/lake-manifest.json", "bootstrap/lean-toolchain"]
    manifest = json.loads((ROOT / names[1]).read_text(encoding="utf-8"))
    commits = {}
    for entry in manifest["packages"]:
        name, pin = entry["name"], entry["rev"]
        p = packages / name
        rev = subprocess.check_output(["git", "-C", p, "rev-parse", "HEAD"], text=True).strip()
        if rev != pin:
            raise RuntimeError(f"Dependency pin mismatch: {name} ({rev} != {pin})")
        dirty = subprocess.check_output(
            ["git", "--no-optional-locks", "-C", p, "status", "--porcelain", "--untracked-files=no"], text=True
        )
        if dirty.strip():
            raise RuntimeError(f"Pinned dependency has tracked changes: {name}")
        commits[name] = pin
    return names, commits


def module_graph(source_root, source_paths, targets):
    sources = {path.relative_to(source_root).with_suffix("").as_posix().replace("/", "."): path
               for path in source_paths}
    imports = {}
    for name, path in sources.items():
        source = path.read_text(encoding="utf-8")
        uncommented = re.sub(r"--[^\n]*|/\-.*?\-/", "", source, flags=re.S)
        if re.search(r"(?m)^\s*(?:axiom|unsafe\s+(?:def|theorem))\b"
                     r"|\b(?:sorry|admit|native_decide)\b", uncommented):
            raise RuntimeError(f"Forbidden declaration or proof escape in {path}")
        imports[name] = [dependency for dependency in
                         re.findall(r"(?m)^(?:public )?import\s+(\S+)", source)
                         if dependency in sources]

    graph = graphlib.TopologicalSorter()

    def add(name):
        if name not in sources:
            raise RuntimeError(f"Unknown local module {name}")
        if name not in included:
            included.add(name)
            graph.add(name, *imports[name])
            for dependency in imports[name]:
                add(dependency)

    included = set()
    for target in targets or sources:
        add(target)
    return sources, imports, graph


def check_axioms(output):
    for observed in re.findall(r"depends on axioms:\s*\[([^\]]*)\]", output):
        extra = {axiom.strip() for axiom in observed.split(",")} - FOUNDATIONAL_AXIOMS
        if extra:
            raise RuntimeError(f"Forbidden axioms: {sorted(extra)}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("paper", choices=("glasby", "stieltjes"))
    parser.add_argument("targets", nargs="*")
    parser.add_argument("--toolchain", type=Path, required=True)
    parser.add_argument("--packages", type=Path, required=True)
    parser.add_argument("--cache", type=Path, required=True)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--fresh", action="store_true", help="Recompile project modules, using only the pinned dependency cache.")
    parser.add_argument("--receipt", type=Path, help="Write a hash-bound native build observation JSON, not a release receipt.")
    parser.add_argument("--kernel-replay", action="store_true", help="Also replay each project module with the bundled Lean kernel checker.")
    args = parser.parse_args()
    lean = args.toolchain.resolve() / "bin" / ("lean.exe" if os.name == "nt" else "lean")
    packages = args.packages.resolve()
    config_names, pins = pinned_inputs(packages)
    revision = pins["mathlib"]
    config_hashes = {p: sha(ROOT / p) for p in config_names}
    manuscript, canonical = PAPERS[args.paper]
    if sha(ROOT / manuscript) != canonical:
        raise RuntimeError(f"Canonical manuscript hash mismatch: {manuscript}")
    executed_at = datetime.now(timezone.utc).isoformat()
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    backend = version.lower()
    host_ok = ("windows" in backend or "mingw" in backend) if os.name == "nt" else "linux" in backend
    if revision != MATHLIB or TOOLCHAIN not in version or not host_ok:
        raise RuntimeError(f"Unexpected toolchain {version} or mathlib revision {revision}")
    print(version, flush=True)

    if args.paper == "glasby":
        source_root = ROOT / "work"
        source_paths = sorted(source_root.glob("*.lean"))
    else:
        source_root = ROOT / "truncated-stieltjes-peaks" / "lean4"
        source_paths = sorted((source_root / "TruncatedStieltjesPeaks").glob("*.lean"))
    sources, imports, graph = module_graph(source_root, source_paths, args.targets)
    out = args.cache.resolve() / ("windows-native" if os.name == "nt" else "linux-native") / args.paper
    out.mkdir(parents=True, exist_ok=True)
    tool_hash = sha(lean)
    checker = lean.with_name("leanchecker.exe" if os.name == "nt" else "leanchecker")
    if args.kernel_replay and not checker.is_file():
        raise RuntimeError("Explicit kernel replay requested, but bundled leanchecker is unavailable")
    env = {**os.environ, "PATH": str(lean.parent) + os.pathsep + os.environ.get("PATH", ""),
           "LEAN_PATH": os.pathsep.join(
        [str(out), *(str(package / ".lake/build/lib/lean") for package in sorted(packages.iterdir())
                     if package.is_dir())]
    )}

    completed_hashes = {}
    salt = "\0".join((
        version, platform.system(), platform.machine(), tool_hash,
        *(config_hashes[p] for p in config_names), *FLAGS,
    )).encode()
    modules = {}

    def check(name, fingerprint):
        source = sources[name]
        relpath = source.relative_to(source_root)
        olean = out / relpath.with_suffix(".olean")
        olean.parent.mkdir(parents=True, exist_ok=True)
        stamp = olean.with_suffix(".sha256")
        log = olean.with_suffix(".audit.log")
        failure = olean.with_suffix(".failed.log")
        source_hash = sha(source)
        artifact_receipt = olean.with_suffix(".artifact.json")
        if (not args.fresh and olean.is_file() and stamp.is_file() and log.is_file()
                and artifact_receipt.is_file() and
                stamp.read_text(encoding="utf-8") == fingerprint):
            inventory = json.loads(artifact_receipt.read_text(encoding="utf-8"))
            if inventory["artifacts"] != artifacts(olean) or inventory["log_sha256"] != sha(log):
                raise RuntimeError(f"Unexpected changed outputs for cached module {name}; run --fresh.")
            output = log.read_text(encoding="utf-8")
            check_axioms(output)
            return f"REUSE {name}\n{output}", module_record(source, output, olean, log, source_hash, True)

        stamp.unlink(missing_ok=True)
        result = subprocess.run(
            [lean, *FLAGS, "-o", olean, "-i", olean.with_suffix(".ilean"), relpath],
            cwd=source_root, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            text=True, encoding="utf-8",
        )
        output = result.stdout
        if result.returncode:
            failure.write_text(output, encoding="utf-8")
            raise RuntimeError(f"CHECK {name} exit={result.returncode}\n{output}")
        check_axioms(output)
        failure.unlink(missing_ok=True)
        log.write_text(output, encoding="utf-8")
        record = module_record(source, output, olean, log, source_hash, False)
        artifact_receipt.write_text(json.dumps({
            "artifacts": record["artifacts"], "log_sha256": record["log_sha256"],
        }, sort_keys=True), encoding="utf-8")
        stamp.write_text(fingerprint, encoding="utf-8")
        return f"CHECK {name} exit=0\n{output}", record

    def artifacts(olean):
        outputs = [olean, olean.with_suffix(".ilean"), olean.with_suffix(".ir"),
                   olean.with_suffix(".olean.server"), olean.with_suffix(".olean.private")]
        if not olean.is_file():
            raise RuntimeError(f"Successful build did not leave an object for {olean.name}")
        return {p.relative_to(out).as_posix(): sha(p) for p in outputs if p.is_file()}

    def module_record(source, output, olean, log, source_hash, reused):
        if sha(source) != source_hash:
            raise RuntimeError(f"Source changed during replay: {source.name}")
        return {
            "source": source.relative_to(ROOT).as_posix(), "sha256": source_hash,
            "reused": reused, "artifacts": artifacts(olean), "log_sha256": sha(log),
            "axiom_roots": report_roots(source, output),
        }

    graph.prepare()
    with ThreadPoolExecutor(max_workers=args.jobs) as executor:
        running = {}
        while graph.is_active():
            for name in graph.get_ready():
                digest = hashlib.sha256(salt + sources[name].read_bytes())
                for dependency in imports[name]:
                    digest.update(completed_hashes[dependency].encode())
                fingerprint = digest.hexdigest()
                running[executor.submit(check, name, fingerprint)] = (name, fingerprint)
            finished, _ = wait(running, return_when=FIRST_COMPLETED)
            for future in sorted(finished, key=lambda item: running[item][0]):
                name, fingerprint = running.pop(future)
                transcript, modules[name] = future.result()
                print(transcript, end="", flush=True)
                completed_hashes[name] = fingerprint
                graph.done(name)
    checked = []
    if args.kernel_replay:
        # Run one project name at a time; leanchecker matches prefixes, so
        # also reject any non-exact output before attesting the result.
        for name in sorted(modules):
            batch = [name]
            command = [checker, "--verbose", *batch]
            result = subprocess.run(command, cwd=source_root, env=env,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                    text=True, encoding="utf-8")
            if result.returncode:
                raise RuntimeError(f"Bundled leanchecker failed for {batch}:\n{result.stdout}")
            outputs = set(re.findall(r"^replaying (.+)$", result.stdout, re.M))
            if outputs != set(batch):
                raise RuntimeError(f"Bundled leanchecker output missing or out of scope: {outputs}")
            checked.extend(sorted(outputs))
            print(result.stdout, end="", flush=True)

    if any(sha(ROOT / p) != h for p, h in config_hashes.items()) or sha(ROOT / manuscript) != canonical:
        raise RuntimeError("Manuscript or Lake config changed during replay.")
    for item in modules.values():
        if sha(ROOT / item["source"]) != item["sha256"]:
            raise RuntimeError("Project source changed during replay.")
        if any(sha(out / p) != h for p, h in item["artifacts"].items()):
            raise RuntimeError("Project object changed during replay.")
    if args.receipt:
        scope = {"manuscript": {"path": manuscript, "sha256": canonical},
                 "config_sha256": config_hashes, "dependency_commits": pins,
                 "source_sha256": {v["source"]: v["sha256"] for v in modules.values()}}
        scope_digest = hashlib.sha256(json.dumps(scope, sort_keys=True, separators=(",", ":")).encode()).hexdigest()
        receipt = {
            "kind": "native-build-observation-not-paper-acceptance", "paper": args.paper,
            "scope": scope, "source_scope_sha256": scope_digest,
            "host": {"os": platform.system(), "arch": platform.machine()},
            "compiler": {"version": version, "sha256": tool_hash, "flags": FLAGS},
            "executed_at_utc": executed_at, "completed_at_utc": datetime.now(timezone.utc).isoformat(),
            "explicit_targets": args.targets, "fresh_project_modules": args.fresh,
            "modules": modules, "checker": {
                "status": "passed" if args.kernel_replay else "not-run",
                "kind": "bundled Lean kernel replay; not an independent statement comparator",
                "modules": sorted(set(checked)), "sha256": sha(checker) if args.kernel_replay else None,
            },
            "semantic_correspondence_verified": False, "signed_acceptance": False,
        }
        destination = args.receipt.resolve()
        destination.parent.mkdir(parents=True, exist_ok=True)
        temporary = destination.with_suffix(destination.suffix + ".partial")
        temporary.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")
        os.replace(temporary, destination)
    print(f"KERNEL CACHE PASS paper={args.paper} modules={len(completed_hashes)}")


if __name__ == "__main__":
    main()
