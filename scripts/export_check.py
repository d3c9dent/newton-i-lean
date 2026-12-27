#!/usr/bin/env python3
"""Check the transitive export of the named theorems with kernel executables."""

import argparse
import datetime
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import time

sys.dont_write_bytecode = True
from verify import (ROOT, ALLOWED, TARGETS, ENV, check, inputs, artifacts, check_dependencies,
                    capture)

CHECKERS = ("leanchecker-paranoid", "nanoda_bin", "con-leche", "con-ron", "lean4lean")


def named():
    path = ROOT / "audit/CheckStatement.lean"
    names = re.findall(r"(?m)^#print axioms ([\w.]+)$", path.read_text(encoding="utf-8"))
    check(len(set(names)) == len(names) and set(TARGETS) <= set(names), "Invalid theorem list")
    return names


def local_inventory(path, log):
    # Names are arrays of string and numeric components, just as in the export.
    roots = {}
    for line in path.read_bytes().splitlines():
        parts, is_theorem = json.loads(line)
        key = tuple(parts)
        check(key and type(is_theorem) is bool and key not in roots, "Invalid root in inventory")
        roots[key] = is_theorem
    base = re.search(r"(?m)^REPLAY declarations=(\d+) theorems=(\d+) helpers=(\d+)$", log)
    copies = re.search(r"(?m)^DUPLICATES identical=(\d+) additional=(\d+)$", log)
    count = re.search(r"(?m)^EXPORTED roots=(\d+)$", log)
    full = re.search(r"(?m)^FULL declarations=(\d+) partial=(\d+) unsafe=(\d+) skipped=0$", log)
    check(base and count and copies and full, "Incomplete pre-export replay")
    extra = int(copies[2])
    check(int(base[1]) + int(base[3]) == int(full[1]) and int(full[2]) + int(full[3]) == int(base[3]),
          "Inconsistent replay counts")
    check(len(roots) == int(count[1]) == int(base[1]) + extra
          and sum(roots.values()) == int(base[2]) + extra, "Incomplete export inventory")
    return roots


def inspect_export(export, targets, roots=None):
    # The kernel programs independently parse and type-check the expressions.
    # Match all roots by exact Lean name and confirm that their declaration
    # kinds agree. Reject any partial definition or unsafe declaration.
    names = {0: ()}
    axioms, hits, exported = set(), set(), set()
    counts = {}
    checksum = hashlib.sha256()
    wanted = {tuple(name.split(".")): name for name in targets}
    heads = (b'{"inductive":', b'{"def":', b'{"opaque":', b'{"axiom":', b'{"thm":', b'{"quot":')

    def record(kind, entry):
        key = names[entry["name"]]
        if key in exported or entry.get("isUnsafe", False) or entry.get("safety", "safe") != "safe":
            raise SystemExit("FAIL  Duplicate or non-safe declaration " + str(key))
        exported.add(key)
        counts[kind] = counts.get(kind, 0) + 1
        if roots is not None and key in roots:
            check((kind == "thm") == roots[key], "Unexpected declaration kind for " + str(key))
        if kind == "axiom":
            name = ".".join(map(str, key))
            check(name in ALLOWED and key == tuple(name.split(".")), "Unpermitted axiom " + name)
            axioms.add(name)
        elif kind == "thm":
            check(type(entry["value"]) is int, "Missing proof for " + str(key))
            if key in wanted:
                hits.add(wanted[key])

    with export.open("rb") as f:
        first = f.readline()
        meta = json.loads(first)["meta"]
        checksum.update(first)
        check(meta["format"]["version"] == "3.1.0", "Wrong export format")
        for line in f:
            checksum.update(line)
            if line.startswith(b'{"in":'):
                rec = json.loads(line)
                entry = rec.get("str", rec.get("num"))
                check(rec["in"] not in names, "Name index redefined")
                names[rec["in"]] = names[entry["pre"]] + (entry.get("str", entry.get("i")),)
            elif line.startswith(heads):
                rec = json.loads(line)
                kind = next(iter(rec))
                if kind == "inductive":
                    for group in ("ctors", "recs", "types"):
                        for item in rec[kind][group]:
                            record(group, item)
                else:
                    record(kind, rec[kind])
    check(axioms == ALLOWED, "Missing expected foundation")
    check(hits == set(targets), "Missing theorems " + repr(set(targets) - hits))
    result = {"metadata": meta, "axioms": sorted(axioms), "targets": sorted(hits),
              "export_thm_records": counts["thm"], "export_bytes": export.stat().st_size,
              "declarations": len(exported), "counts": counts, "export_sha256": checksum.hexdigest()}
    if roots is not None:
        missing = roots.keys() - exported
        check(not missing, "Missing local roots " + str(list(missing)[:5]))
        result.update(local_roots=len(roots), local_proof_terms=sum(roots.values()))
    return result


def command(bindir, name, jobs, data):
    path = str(data)
    binary = str(bindir / name)
    if name == "nanoda_bin":
        config = dict(use_stdin=False, export_file_path=path,
                      permitted_axioms=sorted(ALLOWED), unpermitted_axiom_hard_error=True,
                      num_threads=jobs, nat_extension=True, string_extension=True,
                      pp_to_stdout=True, print_success_message=True)
        param = data.with_suffix(".nanoda.json")
        param.write_text(json.dumps(config) + "\n", encoding="utf-8")
        return [binary, str(param)]
    if name == "leanchecker-paranoid":
        return [binary, "--from-export", path]
    if name in ("con-leche", "con-ron"):
        return [binary, "--verified", f"--jobs={jobs}", path]
    if name == "lean4lean":
        return [binary, "--import", path]
    raise ValueError(name)


def dispatch(bindir, names, jobs, data, out):
    statuses = {}
    env = dict(ENV, LEAN_ABORT_ON_PANIC="1", LEAN_NUM_THREADS=str(jobs))
    for name in names:
        cmd = command(bindir, name, jobs, data)
        path = out / (name + ".log")
        print("Checking with", name, flush=True)
        start = time.monotonic()
        with path.open("wb") as log:
            status = subprocess.run(cmd, stdout=log, stderr=subprocess.STDOUT, env=env,
                                    cwd=out).returncode
        elapsed = round(time.monotonic() - start, 1)
        statuses[name] = {"exit": status, "seconds": elapsed}
        print(path.read_text(encoding="utf-8", errors="replace")[-1500:].strip(), flush=True)
        print(name, "exit", status, "after", elapsed, "seconds", flush=True)
    return statuses


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--checkers", nargs="+", choices=CHECKERS, default=CHECKERS)
    parser.add_argument("--all-local", action="store_true",
                        help="replay and export every safe local declaration, including extra proofs")
    parser.add_argument("--keep-export", action="store_true", help="retain the large export")
    args = parser.parse_args()
    check(1 <= args.jobs <= 256, "Invalid job count")
    modules, pkgs, key = inputs()
    check(artifacts() == modules, "Build NewtonI first, using scripts/verify.py")
    stamp = datetime.datetime.now(datetime.timezone.utc).strftime("%Y%m%dT%H%M%S.%fZ")
    out = ROOT / "verification" / ("export-" + stamp)
    out.mkdir(parents=True)
    check_dependencies(pkgs, out)
    data = out / "proofs.ndjson"
    bindir = Path(capture("lean", "--print-prefix")) / "bin"
    for name in ["leanexport", *args.checkers]:
        check((bindir / name).is_file(), "Missing binary " + name)
    targets = named()
    roots = None
    if args.all_local:
        print("Replaying all declarations for export in", out.relative_to(ROOT), flush=True)
        inventory = out / "roots.jsonl"
        cmd = ["lake", "env", "lean", "--run", "audit/Replay.lean",
               "--export", str(data), str(inventory)]
        with (out / "export.log").open("wb") as log:
            subprocess.run(cmd, env=dict(ENV, LEAN_ABORT_ON_PANIC="1"), cwd=ROOT, check=True,
                           stdout=log, stderr=subprocess.STDOUT)
        roots = local_inventory(inventory, (out / "export.log").read_text(encoding="utf-8"))
    else:
        print("Exporting", len(targets), "theorems in", out.relative_to(ROOT), flush=True)
        with data.open("wb") as dest, (out / "export.log").open("wb") as log:
            subprocess.run(["lake", "env", str(bindir / "leanexport"), "NewtonI", "--", *targets],
                           env=ENV, cwd=ROOT, check=True, stdout=dest, stderr=log)
    info = inspect_export(data, targets, roots)
    if roots is not None:
        print("Confirmed", len(roots), "local roots including", info["local_proof_terms"],
              "proof terms.", flush=True)
    print("Exported", info["export_thm_records"], "theorem records. SHA-256",
          info["export_sha256"], flush=True)
    print("Found all", len(targets), "targets. Axioms", info["axioms"], flush=True)
    statuses = dispatch(bindir, args.checkers, args.jobs, data, out)
    info.update(checkers=statuses, sha256=key)
    check(inputs()[2] == key, "Changed export inputs")
    ok = all(st["exit"] == 0 for st in statuses.values())
    info.update(status="PASS" if ok else "FAIL")
    (out / "export.json").write_text(json.dumps(info, sort_keys=True, indent=2) + "\n",
                                     encoding="utf-8")
    check(ok, "One or more kernel programs failed")
    if not args.keep_export:
        data.unlink()
    print("PASS", out.relative_to(ROOT) / "export.json", flush=True)


if __name__ == "__main__":
    main()
