#!/usr/bin/env python3
"""Compile the entire packaged Lean proof in a separate work directory."""

import argparse
from collections import defaultdict
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from hashlib import sha256
import heapq
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from time import monotonic

ROOT = Path(__file__).resolve().parent
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
AXIOM_REPORT = re.compile(r"'([^'\n]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)")
CELL_FILE = re.compile(r"(FlankBank[0-9]{2}|Transition)(?:Data|Checks|Verified)(\d+)(?:_\d+)?$")
IMPORT_LINE = re.compile(r"((?:public )?(?:meta )?import (?:all )?)([A-Za-z0-9_.]+)")
DIRECT_CHUNK = re.compile(
    r"(?m)^(theorem (?:minus|plus)Chunk\d+_ok : runChunk )(.+) := by decide \+kernel$")
FAST_CHUNK = re.compile(
    r"(?m)^(theorem (?:minus|plus)Chunk\d+_ok_(?:arith|fast) : )fastRun (.+ := by decide \+kernel)$")

def digest(path):
    return sha256(path.read_bytes()).hexdigest()

def load(path):
    return json.loads(path.read_text(encoding="utf-8"))

def save(path, value):
    path.write_text(json.dumps(value, indent=2) + "\n", encoding="utf-8", newline="\n")

def reports_in(body):
    return {name: sorted(a.strip() for a in raw.split(",") if a.strip())
            for name, raw in AXIOM_REPORT.findall(body)}

def combine_cell(names, paths):
    imports = {}
    bodies = []
    for name in names:
        lines = iter(paths[name].read_text(encoding="utf-8").splitlines(keepends=True))
        if next(lines).strip() != "module":
            raise RuntimeError(f"Unexpected Lean module header in {name}.")
        for line in lines:
            statement = line.strip()
            if not statement:
                continue
            match = IMPORT_LINE.fullmatch(statement)
            if not match:
                bodies.append(line + "".join(lines))
                break
            modifier, imported = match.groups()
            if imported not in names and imports.setdefault(imported, modifier) != modifier:
                raise RuntimeError(f"Inconsistent import modifiers for {imported} within {name}.")
    header = "\n".join(modifier + name for name, modifier in imports.items())
    return "module\n\n" + header + "\n\n" + "\n".join(bodies)

def packed_chunk_proofs(source):
    source, direct = DIRECT_CHUNK.subn(
        lambda m: f"{m[1]}{m[2]} :=\n  packedRun_sound (show packedRun {m[2]} from by decide +kernel)",
        source)
    source, fast = FAST_CHUNK.subn(r"\1packedRun \2", source)
    if fast:
        source = source.replace(" := fastRun_sound ", " := packedRun_sound ")
    if direct or fast:
        if "\npublic import PackedCompactSound\n" not in source:
            source = source.replace("module\n\n", "module\n\npublic import PackedCompactSound\n", 1)
        return source
    return None

def completed_cell(work, name, source_sha, expected):
    if not (work / "build" / f"{name}.olean").is_file():
        return False
    for path in (work / "logs").glob(f"{name}*.log"):
        body = path.read_text(encoding="utf-8", errors="replace")
        if (body.startswith(f"Source SHA-256 {source_sha}\n")
            and body.endswith("Lean exit code 0\n")):
            axes = reports_in(body)
            if set(expected) <= axes.keys() and all(set(names) <= AXIOMS for names in axes.values()):
                return True
    return False

def cell_units(original, paths, work, prefer_packed=False):
    groups = defaultdict(list)
    for name, entry in original.items():
        if entry.get("cell_source"):
            match = CELL_FILE.fullmatch(name)
            if match:
                groups[match.groups()].append(name)

    generated = work / "cell-units"
    generated.mkdir(exist_ok=True)
    packed_dir = work / "packed-cell-units"
    if prefer_packed:
        packed_dir.mkdir(exist_ok=True)
    grouped = {name for names in groups.values() for name in names if name != names[-1]}
    result = {}
    for name, entry in original.items():
        if name in grouped:
            continue
        match = CELL_FILE.fullmatch(name)
        if entry.get("cell_source") and match:
            names = groups[match.groups()]
            if "Verified" not in name or not entry.get("audit"):
                raise RuntimeError(f"The last piece of {name} must audit cell_ok.")
            new_imports = list(dict.fromkeys(dep for n in names
                                             for dep in original[n]["imports"] if dep not in names))
            path = generated / f"{name}.lean"
            relative = f"cell-units/{name}.lean"
            contents = combine_cell(names, paths)
            source = contents.encode("utf-8")
            packed = False
            if (prefer_packed and name.startswith("FlankBank")
                and not completed_cell(work, name, sha256(source).hexdigest(), entry["audit"])):
                replacement = packed_chunk_proofs(contents)
                if replacement is not None:
                    source = replacement.encode("utf-8")
                    path = packed_dir / f"{name}.lean"
                    relative = f"packed-cell-units/{name}.lean"
                    if "PackedCompactSound" not in new_imports:
                        new_imports.append("PackedCompactSound")
                    packed = True
            if path.exists():
                if path.read_bytes() != source:
                    raise RuntimeError(f"Generated Lean source differs from previous replay: {path}")
            else:
                path.write_bytes(source)
            paths[name] = path
            result[name] = {**entry, "path": relative, "sha256": sha256(source).hexdigest(),
                            "imports": new_imports, "pieces": [original[n]["sha256"] for n in names],
                            "packed": packed}
        else:
            result[name] = entry

    ordered = {}
    active = set()
    def visit(name):
        if name in ordered:
            return
        if name not in result or name in active:
            raise RuntimeError(f"Unresolved cell proof dependency {name}")
        active.add(name)
        for dep in result[name]["imports"]:
            visit(dep)
        active.remove(name)
        ordered[name] = result[name]
    for name in result:
        visit(name)
    return ordered

def dependencies(packages):
    lock = load(ROOT / "lake-manifest.json")
    paths = []
    revisions = {}
    for item in lock["packages"]:
        name = item["name"]
        directory = packages / name
        revision = subprocess.check_output(
            ["git", "-C", str(directory), "rev-parse", "HEAD"], text=True).strip()
        if revision != item["rev"]:
            raise RuntimeError(f"{name}: expected {item['rev']}, found {revision}")
        revisions[name] = revision
        lib = directory / ".lake/build/lib/lean"
        if lib.is_dir():
            paths.append(lib)
    if not (packages / "mathlib/.lake/build/lib/lean/Mathlib").is_dir():
        raise RuntimeError("Build or fetch the pinned Mathlib dependency cache first.")
    return paths, revisions

def exported_interfaces(libraries, work):
    cached = work / "exported-dependencies.json"
    identity = [str(path.resolve()) for path in libraries]
    if cached.is_file():
        data = load(cached)
        if data["libraries"] == identity:
            return data["interfaces"]

    artifacts = {}
    for lib in libraries:
        for folder, _, filenames in os.walk(lib):
            directory = Path(folder)
            prefix = directory.relative_to(lib).parts
            entries = set(filenames)
            for file in filenames:
                if not file.endswith(".olean") or file + ".private" not in entries:
                    continue
                stem = file.removesuffix(".olean")
                parts = [[str(directory / file)]]
                sig, ir = stem + ".ir.sig", stem + ".ir"
                if sig in entries:
                    if ir not in entries:
                        continue
                    parts.append([str(directory / sig), str(directory / ir)])
                artifacts.setdefault(".".join([*prefix, stem]), parts)
    save(cached, {"libraries": identity, "interfaces": artifacts})
    return artifacts

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, required=True, help="separate build and log directory")
    parser.add_argument("--packages", type=Path, default=ROOT / ".lake/packages",
                        help="pinned Lake dependency checkouts, with built libraries")
    parser.add_argument("--lean", default="lean", help="Lean executable or PATH command")
    parser.add_argument("--jobs", type=int, default=2, help="concurrent one-threaded Lean processes")
    cell_mode = parser.add_mutually_exclusive_group()
    cell_mode.add_argument("--split-cells", action="store_true",
                           help="compile each individual cell source file as a separate module")
    cell_mode.add_argument("--packed-replay", action="store_true",
                           help="use the verified integer packing lemma for remaining direct cell arithmetic")
    parser.add_argument("--exported-deps", action="store_true",
                        help="resolve exported Lean dependency interfaces to reduce memory use")
    parser.add_argument("--resume", action="store_true", help="reuse verified output in the same work directory")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    work = args.work.resolve()
    if work == ROOT or ROOT.is_relative_to(work) or work.is_relative_to(ROOT / "lean"):
        parser.error("The work directory must be separate from the source inputs.")
    lean = shutil.which(args.lean)
    if lean is None:
        parser.error(f"Cannot find the Lean executable {args.lean!r}")
    manifest = ROOT / "LEAN_SOURCES.json"
    plan = load(manifest)
    runner_digest = digest(Path(__file__))
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if "4.37.0-rc1" not in version or plan["lean_commit"] not in version:
        raise RuntimeError(f"Unexpected Lean version: {version}")
    library_paths, revisions = dependencies(args.packages.resolve())
    modules = plan["modules"]
    paths = {}
    for name, entry in modules.items():
        path = (ROOT / entry["path"]).resolve()
        if (not path.is_relative_to(ROOT / "lean") or path.stem != name
            or digest(path) != entry["sha256"]):
            raise RuntimeError(f"Source identity mismatch: {entry['path']}")
        paths[name] = path

    state = {"manifest_sha256": digest(manifest), "lean": version, "dependencies": revisions}
    work.mkdir(parents=True, exist_ok=args.resume)
    state_file = work / "inputs.json"
    if args.resume:
        if load(state_file) != state:
            raise RuntimeError("The work directory belongs to different source or dependency inputs.")
    else:
        save(state_file, state)
    if not args.split_cells:
        modules = cell_units(modules, paths, work, prefer_packed=args.packed_replay)
    order = {name: i for i, name in enumerate(modules)}
    print(f"Validated {len(plan['modules'])} sources for {len(modules)} compilation units.", flush=True)
    build = work / "build"
    logs = work / "logs"
    tmp = work / "tmp"
    for path in (build, logs, tmp):
        path.mkdir(exist_ok=args.resume)
    exported = {}
    if args.exported_deps:
        sysroot = Path(subprocess.check_output([lean, "--print-prefix"], text=True).strip()).resolve()
        exported = exported_interfaces([*library_paths, sysroot / "lib/lean"], work)
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(map(str, [build, *library_paths]))
    for key in ("TEMP", "TMP", "TMPDIR"):
        env[key] = str(tmp)

    def check_log(name, path):
        if not path.is_file() or not (build / f"{name}.olean").is_file():
            return None
        body = path.read_text(encoding="utf-8", errors="replace")
        lines = body.splitlines()
        if not lines or lines[0] != f"Source SHA-256 {modules[name]['sha256']}" or lines[-1] != "Lean exit code 0":
            return None
        reports = reports_in(body)
        if set(modules[name].get("audit", [])) - reports.keys():
            return None
        if any(set(names) - AXIOMS for names in reports.values()):
            return None
        result = {"log": path.name, "log_sha256": digest(path),
                  "source_sha256": modules[name]["sha256"], "axioms": reports}
        if "pieces" in modules[name]:
            result["constituent_source_sha256"] = modules[name]["pieces"]
            result["packed_conversion"] = modules[name]["packed"]
        return result

    checked = {}
    if args.resume:
        candidates = defaultdict(list)
        for path in logs.glob("*.log"):
            candidates[path.name.split(".", 1)[0]].append(path)
        for name in modules:
            if not all(dep in checked for dep in modules[name]["imports"]):
                continue
            for log in sorted(candidates[name], reverse=True):
                result = check_log(name, log)
                if result is not None:
                    checked[name] = result
                    break
        print(f"Resuming with {len(checked)} checked modules.", flush=True)

    direct = {name: set(entry["imports"]) for name, entry in modules.items()}
    cell_dependencies = {}
    for name, entry in modules.items():
        reachable = set()
        for dep in entry["imports"]:
            reachable.update(cell_dependencies[dep])
            if modules[dep].get("cell_source"):
                reachable.add(dep)
        cell_dependencies[name] = reachable

    def compile_one(name):
        entry = modules[name]
        source = paths[name]
        base = name
        attempt = 1
        while (logs / f"{base}.log").exists():
            base = f"{name}.retry{attempt:02d}"
            attempt += 1
        options = []
        setup = None
        with source.open(encoding="utf-8") as stream:
            header = stream.read(8192)
        regular_imports = not re.search(r"(?m)^\s*(?:public )?(?:meta )?import all ", header)
        if entry["module_header"] and regular_imports and (exported or cell_dependencies[name]):
            # These source modules import only public declarations from the cell files.
            # Resolve only exported module data. Keep the IR used by meta imports.
            setup = tmp / f"{base}.setup.json"
            artifacts = dict(exported)
            artifacts.update({dep: [[str(build / f"{dep}.olean")]]
                              for dep in sorted(cell_dependencies[name])})
            save(setup, {"name": name, "isModule": True, "importArts": artifacts,
                         "dynlibs": [], "plugins": [], "options": {}})
            options.append(f"--setup={setup}")
        command = [lean, "--threads=1", "-DElab.async=false", "-DwarningAsError=true", *options,
                   f"--root={source.parent}", "-o", str(build / f"{name}.olean"), str(source)]
        log = logs / f"{base}.log"
        with log.open("x", encoding="utf-8") as out:
            print(f"Source SHA-256 {entry['sha256']}", entry["path"],
                  version, f"Mathlib {revisions['mathlib']}", sep="\n", file=out, flush=True)
            try:
                result = subprocess.run(command, cwd=source.parent, env=env, stdout=out,
                                        stderr=subprocess.STDOUT, check=False)
            finally:
                if setup is not None:
                    setup.unlink(missing_ok=True)
            print(f"\nLean exit code {result.returncode}", file=out)
        return check_log(name, log), log

    start = monotonic()
    dependents = defaultdict(list)
    ready = []
    for name in modules:
        if name in checked:
            continue
        direct[name].difference_update(checked)
        for dep in direct[name]:
            dependents[dep].append(name)
        if not direct[name]:
            heapq.heappush(ready, (order[name], name))

    failures = []
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        running = {}
        while ready or running:
            postponed = []
            legacy_running = any(not modules[name]["module_header"] for name in running.values())
            while ready and len(running) < (min(3, args.jobs) if legacy_running else args.jobs):
                i, name = heapq.heappop(ready)
                legacy = not modules[name]["module_header"]
                if legacy and (legacy_running or len(running) >= min(3, args.jobs)):
                    postponed.append((i, name))
                    continue
                running[pool.submit(compile_one, name)] = name
                legacy_running = legacy_running or legacy
            for item in postponed:
                heapq.heappush(ready, item)
            done, _ = wait(running, return_when=FIRST_COMPLETED)
            for job in done:
                name = running.pop(job)
                result, log = job.result()
                if result is None:
                    failures.append((name, log.name))
                    print(f"FAIL {name} ({log})", flush=True)
                    continue
                checked[name] = result
                for dependent in dependents[name]:
                    direct[dependent].remove(name)
                    if not direct[dependent]:
                        heapq.heappush(ready, (order[dependent], dependent))
                if len(checked) % 50 == 0 or name == plan["main"]:
                    print(f"Checked {len(checked)}/{len(modules)} Lean modules", flush=True)

    missing = sorted(set(modules) - checked.keys())
    final = plan["main"]
    audited = {name: checked[name] for name in modules if name in checked and modules[name].get("audit")}
    cells = sum(bool(modules[name].get("cell_source")) for name in audited)
    status = {"inputs": state, "completed": len(checked), "total": len(modules), "audited_cells": cells,
              "packaged_lean_sources": len(plan["modules"]),
              "cell_layout": "split" if args.split_cells else "one compilation per cell",
              "packed_replay": args.packed_replay,
              "exported_dependency_interfaces": args.exported_deps,
              "runner_sha256": runner_digest,
              "failed": failures, "uncompiled": missing, "elapsed_seconds": round(monotonic() - start, 3),
              "main": checked.get(final), "audited_modules": audited}
    suffix = 0
    receipt = work / "receipt.json"
    while receipt.exists():
        suffix += 1
        receipt = work / f"receipt-{suffix}.json"
    save(receipt, status)
    if failures or missing or cells != 646:
        print(f"Replay incomplete. See {receipt}.", file=sys.stderr, flush=True)
        raise SystemExit(1)
    print(f"PASS {len(checked)} Lean modules, {cells} audited cell theorems, {final}.", flush=True)

if __name__ == "__main__":
    main()

