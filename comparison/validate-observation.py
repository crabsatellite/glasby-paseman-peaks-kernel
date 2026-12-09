#!/usr/bin/env python3
"""Check an exact Peaks comparison observation, without treating it as sign-off."""
import argparse
import hashlib
import json
from pathlib import Path
import re

ROOT=Path(__file__).resolve().parent.parent
AXIOMS={"Classical.choice","propext","Quot.sound"}
PIN="d024af099ca4bf2c86f649261ebf59565dc8c622"
PAPERS={
    "glasby":("paper/powered_binomial.tex","38166950fecce8d9afc4cf04ac5b90129f98b7d44bfe3f4750b2544256a2e0af"),
    "stieltjes":("truncated-stieltjes-peaks/paper/stieltjes_peaks.tex",
        "3d28ec96da6a3dc3701b6b27aed0050e6058084d29fd538539025fc9b42702ec"),
}

def sha(p):
    h=hashlib.sha256()
    with p.open("rb") as f:
        for block in iter(lambda:f.read(1048576),b""):
            h.update(block)
    return h.hexdigest()

def read(p):
    return json.loads(p.read_text(encoding="utf-8"))

def check(ok, message):
    if not ok:
        raise RuntimeError(message)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("paper",choices=("glasby","stieltjes"))
    parser.add_argument("receipt",type=Path)
    parser.add_argument("--object-dir",type=Path)
    parser.add_argument("--comparison-closure",action="store_true",
        help="Check an unsigned adapter closure without claiming the full target scope or checker replay.")
    a=parser.parse_args()
    want=set((ROOT/"comparison"/(a.paper+"-modules.txt")).read_text().splitlines())
    d=read(a.receipt)
    check(d["paper"]==a.paper,"Wrong paper.")
    check(PIN in d["compiler"]["version"],"Wrong compiler pin.")
    check(d["compiler"]["flags"]==["--trust=0","-DwarningAsError=true","-DautoImplicit=false"],"Wrong proof flags.")
    got=set(d["modules"])
    if a.comparison_closure:
        check(got<=want and any(n.endswith("Comparison") for n in got)
            and any(n.endswith("Spec") for n in got),"Unexpected adapter closure.")
    else:
        check(got==want==set(d["checker"]["modules"]) and d["checker"]["status"]=="passed",
            "Missing or extra build, source scope or checker targets.")
    scope=d["scope"]
    check(hashlib.sha256(json.dumps(scope,sort_keys=True,separators=(",",":")).encode()).hexdigest()
        ==d["source_scope_sha256"],"Changed scope digest.")
    tex,digest=PAPERS[a.paper]
    check(scope["manuscript"]=={"path":tex,"sha256":digest} and sha(ROOT/tex)==digest,"Changed manuscript.")
    for rel,h in scope["config_sha256"].items():
        check(sha(ROOT/rel)==h,"Changed configuration: "+rel)
    manifest=read(ROOT/"bootstrap/lake-manifest.json")
    check({x["name"]:x["rev"] for x in manifest["packages"]}==scope["dependency_commits"],"Changed package pins.")
    check(scope["source_sha256"]=={m["source"]:m["sha256"] for m in d["modules"].values()},"Bad source index.")
    roots=set()
    for n, m in d["modules"].items():
        p=ROOT/m["source"]
        check(sha(p)==m["sha256"],"Changed source: "+m["source"])
        code=p.read_text(encoding="utf-8")
        if n.startswith("Manuscript") or ".Manuscript" in n:
            if n.endswith("Spec"):
                check(not re.search(r"(?m)^import\s+(?!Mathlib\.)",code),"Spec imported a proof module.")
            wanted=re.findall(r"(?m)^#print axioms (\S+)",code)
            check(wanted==[r["name"] for r in m["axiom_roots"]],"Missing adapter audit roots.")
        for r in m["axiom_roots"]:
            check(set(r["axioms"])<=AXIOMS,"Extra axiom at "+r["name"])
            roots.add(r["name"])
        if a.object_dir:
            for p,h in m["artifacts"].items():
                check(sha(a.object_dir/p)==h,"Changed native object: "+p)
    check(not d["signed_acceptance"],"Not an unsigned build observation.")
    print(json.dumps({"paper":a.paper,"scope":d["source_scope_sha256"],"modules":len(got),
        "standard_roots":len(roots),"host":d["host"],"fresh":d["fresh_project_modules"],
        "checker":d["checker"]["status"],"internal_only":True},sort_keys=True))
if __name__=="__main__":
    main()
