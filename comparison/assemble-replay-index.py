#!/usr/bin/env python3
"""Bind completed exact-target native replay logs to their source observation."""
import argparse,hashlib,json,re
from pathlib import Path

P=Path(__file__).resolve().parent
ROOT=P.parent
FOUNDATIONAL={"propext","Classical.choice","Quot.sound"}

def sha(p): return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def load(p): return json.loads(Path(p).read_text(encoding="utf-8"))

def targets(paths):
    names=set()
    for p in paths:
        log=p.read_text(encoding="utf-8")
        expected=re.findall(r"(?m)^replaying (.+)$",log)
        assert expected and len(set(expected))==len(expected) and not names.intersection(expected), p
        assert not re.search(r"(?im)(leanchecker found a problem|uncaught exception|error:|^failed)",log),p
        names.update(expected)
    return names

def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("paper",choices=["glasby","stieltjes"])
    cli.add_argument("scope",type=Path)
    cli.add_argument("--reference",type=Path)
    cli.add_argument("--reference-log",type=Path,nargs="*",default=[])
    cli.add_argument("--new-log",type=Path,nargs="+",required=True)
    cli.add_argument("--native-objects",type=Path,required=True)
    c=cli.parse_args()
    d=load(c.scope); assert d["paper"]==c.paper and not d["signed_acceptance"]
    mods=d["modules"]
    want=set((P/(c.paper+"-modules.txt")).read_text().splitlines())
    assert want==set(mods)
    src=d["scope"]
    assert hashlib.sha256(json.dumps(src,sort_keys=True,separators=(",",":")).encode()).hexdigest()==d["source_scope_sha256"]
    assert src["source_sha256"]=={m["source"]:m["sha256"] for m in mods.values()}
    assert sha(ROOT/src["manuscript"]["path"])==src["manuscript"]["sha256"]
    for rel,value in src["config_sha256"].items():
        assert sha(ROOT/rel)==value,rel
    if c.reference:
        ref=load(c.reference)
        assert ref["paper"]==c.paper and set(ref["modules"])==targets(c.reference_log)
        assert ref["scope"]["manuscript"]==src["manuscript"] and ref["compiler"]==d["compiler"] and ref["host"]==d["host"]
        for n,m in ref["modules"].items():
            for k in ("source","sha256","artifacts","log_sha256","axiom_roots"):
                assert m[k]==mods[n][k],(n,k)
        already=set(ref["modules"])
    else:
        assert not c.reference_log
        already=set()
    done=targets(c.new_log)
    assert not done&already and done|already==want, (sorted(want-done-already),sorted(done-want))
    roots=set()
    for m in mods.values():
        assert sha(ROOT/m["source"])==m["sha256"],m["source"]
        for p,h in m["artifacts"].items():
            assert sha(c.native_objects/p)==h,p
        for q in m["axiom_roots"]:
            assert set(q["axioms"])<=FOUNDATIONAL,q
            roots.add(q["name"])
    print(json.dumps({"kind":"exact-target replay index, unsigned, not paper acceptance","paper":c.paper,
        "scope_sha256":d["source_scope_sha256"],"observation_sha256":sha(c.scope),"host":d["host"],
        "reference_observation_sha256":sha(c.reference) if c.reference else None,
        "reference_target_count":len(already),"new_target_count":len(done),"checked_target_count":len(want),
        "distinct_standard_roots":len(roots),"log_sha256":{p.name:sha(p) for p in c.reference_log+c.new_log},
        "signed_acceptance":False,"independent_statement_acceptance":False},indent=2,sort_keys=True))
if __name__=="__main__":
    main()
