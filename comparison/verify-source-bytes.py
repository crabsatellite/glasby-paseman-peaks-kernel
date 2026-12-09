#!/usr/bin/env python3
"""Verify an extracted source copy byte-for-byte before using dependency caches."""
import argparse
import hashlib
import json
from pathlib import Path, PurePosixPath
import re

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--root",type=Path,required=True)
    p.add_argument("--manifest",type=Path,required=True)
    a=p.parse_args()
    root=a.root.resolve(strict=True)
    inv=json.loads(a.manifest.read_text(encoding="utf-8"))
    if inv.get("schema")!="lean-source-bytes-v1" or not inv.get("files"):
        raise RuntimeError("Invalid source-byte inventory.")
    for rel,want in inv["files"].items():
        name=PurePosixPath(rel)
        if name.is_absolute() or any(x in name.parts for x in ("..",".")) or "\\" in rel or ":" in rel:
            raise RuntimeError("Invalid inventory path.")
        f=(root/rel).resolve(strict=True)
        if root not in f.parents or not f.is_file() or not re.fullmatch(r"[0-9a-f]{64}",want):
            raise RuntimeError("Invalid source input: "+rel)
        h=hashlib.sha256()
        with f.open("rb") as raw:
            for block in iter(lambda: raw.read(1024*1024),b""):
                h.update(block)
        if h.hexdigest()!=want:
            raise RuntimeError("Source byte mismatch: "+rel)
    print(f"Verified {len(inv['files'])} exact raw source/configuration hashes.")

if __name__=="__main__":
    main()
