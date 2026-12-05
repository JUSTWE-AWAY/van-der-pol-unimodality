#!/usr/bin/env python3
"""Replay existing exact certificates with the Python standard library only."""

import argparse
from datetime import datetime, timezone
from fractions import Fraction
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
from time import perf_counter


ROOT=Path(__file__).resolve().parent
CERT=ROOT/"certificates"
SOURCES=ROOT/"SOURCE_MAP.json"
WEAK_FILES=("candidate02.json","certificate02.json","certify_sensitivities.py",
            "exact_poly3.py","verify_sensitivities_independent.py")
COMPACT_FILES=("01-inc.cert.gz","02-inc.cert.gz","03-inc.cert.gz","04-transition.cert.gz",
               "05-dec.cert.gz","06-dec.cert.gz","07-dec.cert.gz")
UPPER_ALTERNATIVE=("part-01.cert.gz","part-02.cert.gz","part-03.cert.gz",
                   "part-04.cert.gz","part-05-tight.cert.gz")
LOADER=("import pathlib,runpy,sys;p=pathlib.Path(sys.argv.pop(1)).resolve();"
        "sys.path.insert(0,str(p.parent));runpy.run_path(str(p),run_name='__main__')")


def sha(path): return hashlib.sha256(path.read_bytes()).hexdigest()


def verify_sources():
    data=json.loads(SOURCES.read_text(encoding="utf-8"))
    for rel,info in data["files"].items():
        path=(ROOT/rel).resolve(strict=True)
        if not path.is_relative_to(ROOT) or sha(path)!=info["sha256"]:
            raise RuntimeError(f"Frozen source identity mismatch: {rel}")
    return len(data["files"])


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--part",choices=("all","weak","weak-independent","compact","strong","upper","check-inputs"),default="all")
    p.add_argument("--out",type=Path,help="fresh directory for all replay outputs")
    a=p.parse_args()
    if sys.flags.optimize: p.error("Do not use Python optimization: frozen checkers use assertions")
    before=verify_sources(); print(f"PASS {before} source hashes",flush=True)
    if a.part=="check-inputs": return
    if a.out is None: p.error("--out is required for replay")
    out=a.out.resolve()
    if out==ROOT or ROOT.is_relative_to(out) or out.is_relative_to(CERT) or out.is_relative_to(ROOT/"lean"):
        p.error("Choose a separate output directory, for example replay")
    out.mkdir(parents=True,exist_ok=False); temporary=out/"tmp"; temporary.mkdir()
    env=os.environ.copy()
    for name in ("TEMP","TMP","TMPDIR"): env[name]=str(temporary)
    env["PYTHONDONTWRITEBYTECODE"]="1"
    py=[sys.executable,"-I","-B"]
    results=[]; semantic=[]

    def run(name,source,args,cwd=out,loader=False):
        command=[*py,*(["-c",LOADER] if loader else []),str(source),*map(str,args)]
        log=out/(name+".log"); start=perf_counter()
        now=datetime.now(timezone.utc).isoformat()
        with log.open("x",encoding="utf-8") as handle:
            completed=subprocess.run(command,cwd=cwd,env=env,stdout=handle,stderr=subprocess.STDOUT,check=False)
            handle.write(f"\nPython exit code {completed.returncode}\n")
        used=perf_counter()-start
        results.append({"name":name,"argv_after_python":command[1:],"started_utc":now,"exit_code":completed.returncode,
                        "seconds":used,"log":log.name,"log_sha256":sha(log)})
        print(f"{name}: exit {completed.returncode}, {used:.2f}s",flush=True)
        return completed.returncode==0

    def checked(name,condition):
        semantic.append({"name":name,"pass":bool(condition)})
        print(f"{name}: {'PASS' if condition else 'FAIL'}",flush=True)

    if a.part in ("all","weak","weak-independent"):
        weak=out/"weak"; weak.mkdir()
        for f in WEAK_FILES: shutil.copyfile(CERT/"weak"/f,weak/f)
        if a.part!="weak-independent" and run("weak-primary",weak/"certify_sensitivities.py",
                ["--candidate","candidate02.json","--out","recomputed.json"],loader=True):
            pinned=json.loads((weak/"certificate02.json").read_text(encoding="utf-8"))
            recomputed=json.loads((weak/"recomputed.json").read_text(encoding="utf-8"))
            checked("weak certificate exact-field identity",all(pinned[k]==recomputed[k] for k in
                    ("candidate_sha256","m","cell_count","uniform_errors","true_G3_bounds","G_over_mu_at_bmax_lower")))
        run("weak-independent",weak/"verify_sensitivities_independent.py",
                ["--certificate","certificate02.json","--out","independent.json"],loader=True)

    if a.part in ("all","compact"):
        base=CERT/"compact"
        flags=["--lo","1/4","--hi","20","--transition-lo","16/5","--transition-hi","17/5"]
        for name,script in (("compact-primary","verify_unimodality.py"),("compact-independent","audit_unimodality.py")):
            run(name,base/script,[*flags,*[base/f for f in COMPACT_FILES]])

    if a.part in ("all","strong"):
        base=CERT/"strong"; target=out/"strong-fold.json"
        if run("strong-primary",base/"verify_fold_lower.py",["--at20","--data",target]):
            actual=json.loads(target.read_text(encoding="utf-8")); expected=json.loads((base/"fold-lower-mu20.json").read_text(encoding="utf-8"))
            checked("strong 192-cell exact identity",actual==expected and len(actual)==192 and Fraction(actual[-1][-1])>Fraction(191,200))

    if a.part in ("all","upper"):
        base=CERT/"upper"; data=base/"compact-1over128-to-sixteen.json.gz"
        run("upper-primary",base/"verify_scalar_envelope.py",["--extend-to-zero",data])
        run("upper-independent",base/"audit_coordinator_certificate.py",[data,"--lo","1/128","--hi","16","--extend-zero"])
        run("upper-strong-constants",base/"verify_coord_m16.py",[])
        run("upper-alternative",base/"verify_certificate.py",["--lo","1/4","--hi","16",*[base/f for f in UPPER_ALTERNATIVE]])

    after=verify_sources()
    receipt={"part":a.part,"python":sys.version,"platform":platform.platform(),"source_map_sha256":sha(SOURCES),
             "source_count_before":before,"source_count_after":after,"runs":results,"additional_checks":semantic}
    (out/"receipt.json").write_text(json.dumps(receipt,indent=2,ensure_ascii=False)+"\n",encoding="utf-8")
    if any(x["exit_code"] for x in results) or not all(x["pass"] for x in semantic): raise SystemExit(1)
    print(f"PASS {len(results)} exact replay commands; source hashes unchanged",flush=True)


if __name__=="__main__": main()
