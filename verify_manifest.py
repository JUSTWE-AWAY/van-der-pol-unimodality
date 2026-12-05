#!/usr/bin/env python3
"""Verify all listed release files without modifying the checkout."""

import hashlib
from pathlib import Path
import re


ROOT=Path(__file__).resolve().parent


def digest(path):
    h=hashlib.sha256()
    with path.open("rb") as f:
        for block in iter(lambda:f.read(1<<20),b""): h.update(block)
    return h.hexdigest()


def main():
    seen=set()
    for line in (ROOT/"MANIFEST.sha256").read_text(encoding="utf-8").splitlines():
        match=re.fullmatch(r"([0-9a-f]{64})  (.+)",line)
        if not match: raise RuntimeError("invalid manifest entry")
        expected,rel=match.groups(); p=ROOT/rel
        if p.is_absolute() and not p.resolve(strict=True).is_relative_to(ROOT):
            raise RuntimeError(f"path escapes release: {rel}")
        if rel in seen or rel=="MANIFEST.sha256" or not p.is_file() or digest(p)!=expected:
            raise RuntimeError(f"invalid or changed release member: {rel}")
        seen.add(rel)
    if not seen: raise RuntimeError("empty manifest")
    print(f"PASS all {len(seen)} release files")


if __name__=="__main__": main()
