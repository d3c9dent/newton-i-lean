#!/usr/bin/env python3
"""Build the pinned Newton-I sources, inspect the statements and replay the proofs."""

import argparse
import collections
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
BUILT = ROOT / ".lake/build"
LIB = BUILT / "lib/lean"
PACKAGES = ROOT / ".lake/packages"
PROJECTS = ("NewtonI", "CoulombR3", "ColdMeanField")
MAIN = "NewtonI.Specification.Review.theorem_A_revised"
TV = "NewtonI.Specification.Review.p_tv_revised"
TARGETS = ("NewtonI.theorem_A", "NewtonI.independent_physical_phases",
           "NewtonI.Specification.verified", MAIN, TV)
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
RECORD = ROOT / "audit/inputs.sha256"
CONFIG = {"lean-toolchain", "lake-manifest.json", "lakefile.toml"}
TOOLS = {"audit/DependencyPaths.lean", "audit/Axioms.lean", "audit/Replay.lean", "audit/CheckStatement.lean",
         "scripts/verify.py", "scripts/export_check.py"}
ENV = os.environ.copy()
for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "ELAN_TOOLCHAIN",
            "LAKE_PACKAGES_DIR", "LAKE_CONFIG", "LAKE_OVERRIDE_LEAN"):
    ENV.pop(key, None)
ENV.setdefault("LEAN_NUM_THREADS", "2")
ENV["GIT_OPTIONAL_LOCKS"] = "0"


def check(ok, msg):
    if not ok:
        raise SystemExit("FAIL  " + msg)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def module(path):
    return ".".join(path.with_suffix("").parts)


def inputs():
    entries = {}
    for line in RECORD.read_text(encoding="utf-8").splitlines():
        match = re.fullmatch(r"([0-9a-f]{64})  ([\w./-]+)", line)
        check(match, "Malformed input record")
        sha, key = match.groups()
        path = ROOT / key
        check(key not in entries and path.is_file() and path.resolve() == path
              and path.is_relative_to(ROOT) and not Path(key).is_absolute(),
              "Missing, duplicate or linked input " + key)
        check(digest(path) == sha, "Changed input " + key)
        entries[key] = sha
    files = {Path("NewtonI.lean")}
    for name in PROJECTS:
        files.update(path.relative_to(ROOT) for path in (ROOT / name).rglob("*.lean"))
    keys = {p.as_posix() for p in files}
    check(set(entries) == keys | CONFIG | TOOLS, "Unexpected or missing sources")
    modules = {module(p): p for p in files}
    check(len(modules) == len(keys), "Duplicate module")
    todo, seen = ["NewtonI"], set()
    while todo:
        name = todo.pop()
        if name in seen:
            continue
        check(name in modules, "Missing module " + name)
        seen.add(name)
        body = (ROOT / modules[name]).read_text(encoding="utf-8")
        if name == "NewtonI.Specification":
            check(re.findall(r"(?m)^import (.*)$", body) == ["Mathlib"], "Non-standalone target")
        if name == "NewtonI.RevisedStatement":
            check(re.findall(r"(?m)^import (.*)$", body) == ["NewtonI.Specification"],
                  "Unexpected import in revised statements")
        for dep in re.findall(r"(?m)^[ \t]*(?:(?:public|private|meta) )*import +([\w.]+)", body):
            if dep.split(".")[0] != "Mathlib":
                check(dep.split(".")[0] in PROJECTS, "Unexpected import " + dep)
                todo.append(dep)
    check(seen == set(modules), "Unreachable sources " + str(set(modules) - seen))
    pinned = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    check(pinned["name"] == "NewtonI" and pinned["packagesDir"] == ".lake/packages",
          "Unexpected project or package directory")
    for pkg in pinned["packages"]:
        check(pkg["type"] == "git" and pkg["url"].startswith("https://github.com/")
              and re.fullmatch(r"[\w-]+", pkg["name"])
              and re.fullmatch(r"[0-9a-f]{40}", pkg["rev"]), "Unpinned dependency")
    source_hash = hashlib.sha256("".join(
        entries[k] + "  " + k + "\n" for k in sorted(keys | CONFIG)).encode()).hexdigest()
    print("Verified", len(entries), "input hashes and", len(seen), "reachable modules.",
          "\nSource and configuration digest", source_hash, flush=True)
    return seen, pinned["packages"], source_hash


def capture(*args):
    return subprocess.check_output(args, cwd=ROOT, env=ENV, text=True,
                                   encoding="utf-8", errors="replace").strip()


def check_dependencies(packages, out):
    prefix = Path(capture("lean", "--print-prefix")).resolve()
    read_path = 'import os,json; print(json.dumps(os.environ["LEAN_PATH"].split(os.pathsep)))'
    paths = [Path(s).resolve() for s in json.loads(
        capture("lake", "env", sys.executable, "-c", read_path)) if s]
    allowed = {LIB, prefix / "lib/lean"}
    revisions = {}
    for pkg in packages:
        d = PACKAGES / pkg["name"]
        check(d.is_dir() and d.resolve() == d, "Linked package " + pkg["name"])
        rev = capture("git", "-C", str(d), "rev-parse", "HEAD")
        check(rev == pkg["rev"], "Wrong revision of " + pkg["name"])
        changes = capture("git", "-C", str(d), "status", "--porcelain", "-uno")
        check(not changes, "Tracked changes in " + pkg["name"])
        revisions[pkg["name"]] = rev
        allowed.add(d / ".lake/build/lib/lean")
    check(LIB in paths and set(paths) <= allowed, "Unexpected Lean search path")
    short = [p.relative_to(ROOT).as_posix() if p.is_relative_to(ROOT) else "<toolchain>/lib/lean"
             for p in paths]
    (out / "dependencies.json").write_text(json.dumps(
        {"LEAN_PATH": short, "commits": revisions}, indent=2) + "\n", encoding="utf-8")
    print("Checked", len(packages), "locked dependencies and", len(paths),
          "search directories.", flush=True)


def drop_setups(names):
    # Optional disk saving, only in a new build. Keep the Lean artifacts, traces and C files.
    ir = BUILT / "ir"
    for path in ir.rglob("*.setup.json"):
        stem = path.relative_to(ir).as_posix()[:-len(".setup.json")]
        if stem.replace("/", ".") not in names or path.resolve() != path:
            continue
        if (LIB / (stem + ".olean")).is_file() and (LIB / (stem + ".trace")).is_file():
            if time.time() - path.stat().st_mtime > 90:
                path.unlink()


def run(out, name, *args, trim=None):
    path = out / (name + ".log")
    print("Running", " ".join(args), "->", path.relative_to(ROOT), flush=True)
    with path.open("wb") as log:
        with subprocess.Popen(args, cwd=ROOT, env=ENV, stdout=log, stderr=subprocess.STDOUT) as proc:
            while True:
                try:
                    code = proc.wait(timeout=60 if trim else None)
                    break
                except subprocess.TimeoutExpired:
                    drop_setups(trim)
    data = path.read_text(encoding="utf-8", errors="replace")
    if code:
        print(data[-5000:], file=sys.stderr)
        raise SystemExit(f"FAIL  {name} exited with code {code}")
    return data


def artifacts():
    result = set()
    for path in LIB.rglob("*.olean"):
        check(path.resolve() == path and path.stat().st_size, "Linked or empty file " + str(path))
        result.add(module(path.relative_to(LIB)))
    return result


def validate(modules, main, audit, replay, paths):
    expected = set(re.findall(r"(?m)^#print axioms ([\w.]+)$",
                               (ROOT / "audit/CheckStatement.lean").read_text(encoding="utf-8")))
    results = re.findall(r"(?m)^'([\w.]+)' depends on axioms: \[([^\]]*)\]$", main)
    check(set(TARGETS) <= expected and len(results) == len(expected) and {n for n, _ in results} == expected,
          "Missing axiom check")
    for n, axs in results:
        check({s.strip() for s in axs.split(",")} == ALLOWED, "Unexpected axioms at " + n)
    found = set(re.findall(r"(?m)^MODULE ([\w.]+)$", audit))
    check(found == modules, "Actual imports and sources differ")
    a = re.search(r"(?m)^AUDIT modules=(\d+) declarations=(\d+) theorems=(\d+) helpers=(\d+)$", audit)
    ax = re.search(r"(?m)^AXIOMS \[([^\]]*)\]$", audit)
    check(a and ax and int(a[1]) == len(modules) and int(a[3]) > 0, "Incomplete declaration audit")
    check({s.strip() for s in ax[1].split(",")} == ALLOWED, "Unexpected library axioms")
    spec = re.search(r"(?m)^SPEC declarations=(\d+) other_local_modules=0$", audit)
    check(spec and int(spec[1]) > 0, "Missing Mathlib-only specification audit")
    revised_spec = re.search(r"(?m)^REVISED_SPEC declarations=(\d+) other_local_modules=0$", audit)
    tv_spec = re.search(r"(?m)^TV_SPEC declarations=(\d+) other_local_modules=0$", audit)
    check(revised_spec and tv_spec and min(int(revised_spec[1]), int(tv_spec[1])) > 0,
          "Missing revised specification audit")
    traces = {n: {"declarations": int(d), "modules": int(m)} for n, d, m in re.findall(
        r"(?m)^TRACE ([\w.]+) declarations=(\d+) modules=(\d+) skipped=0$", audit)}
    check(set(traces) == set(TARGETS), "Proof dependency traversal failed")
    required = set(re.findall(r"(?m)^REFERENCE ([\w.]+)$", audit))
    check(len(required) == 45 and required <= expected,
          "Missing or unnamed proof checkpoints")
    path_rows = re.findall(r"(?m)^(ROUTE|OTHER)\t([^\t\n]+)\t([^\t\n]+)\t([^\t\n]+)\t(.+)$", paths)
    totals = re.findall(r"(?m)^TOTAL ([\w.]+) (\d+) (\d+)$", paths)
    check(len(totals) == 2 and {root for root, _, _ in totals} == {MAIN, TV}
          and len(path_rows) == 2 * len(expected), "Missing proof root")
    reached = {}
    for root, size, count in totals:
        rows = [(mode, n, m, path) for mode, src, n, m, path in path_rows if src == root]
        check(int(size) == traces[root]["declarations"] and int(count) == len(rows) == len(expected)
              and {row[1] for row in rows} == expected, "Incomplete paths from " + root)
        used = set()
        for mode, target, owner, path in rows:
            check(owner in modules, "Unexpected owner of " + target)
            if mode == "OTHER":
                check(path == "-", "Invalid separate checkpoint " + target)
            else:
                chain = path.split(" → ")
                check(chain[0] == root and chain[-1] == target and len(chain) == len(set(chain)),
                      "Invalid reference path to " + target)
                used.add(target)
        reached[root] = used
    check(required <= reached[MAIN] and set(TARGETS) - {TV} <= reached[MAIN]
          and {"NewtonI.Specification.Review.statement_iff",
               "NewtonI.Specification.Review.fixedLabels_iff",
               "NewtonI.Specification.Review.maxPeak_eq"} <= reached[MAIN],
          "Required Theorem A branch disconnected")
    check({TV, "NewtonI.Rates.label_rate", "NewtonI.VP.Picard.Initial.proposition_tv",
           "NewtonI.Specification.Review.p_tv_of_label_rate",
           "NewtonI.Specification.Review.recover"} <= reached[TV]
          and "NewtonI.theorem_A" not in reached[TV], "Missing direct proof of total variation")
    used = reached[MAIN] | reached[TV]
    r = re.search(r"(?m)^REPLAY declarations=(\d+) theorems=(\d+) helpers=(\d+)$", replay)
    check(r and int(r[1]) + int(r[3]) == int(a[2]) and r[2] == a[3] and r[3] == a[4],
          "Replay counts differ from the audit")
    companions = re.findall(r"(?m)^COMPANION (\S+) (partial|unsafe) controls=pass$", replay)
    seen = {n: ("partial" if partial == "true" else "unsafe") for n, unsafe, partial in
            re.findall(r"(?m)^HELPER \S+ (\S+) unsafe=(true|false) partial=(true|false)$", audit)
            if unsafe != partial}
    full = re.search(r"(?m)^FULL declarations=(\d+) partial=(\d+) unsafe=(\d+) skipped=0$", replay)
    check(full and full[1] == a[2] and len(seen) == len(companions) == int(r[3])
          and dict(companions) == seen and list(seen.values()).count("partial") == int(full[2])
          and list(seen.values()).count("unsafe") == int(full[3]), "Incomplete companion checks")
    check(set(re.findall(r"(?m)^VERIFIED ([\w.]+)$", replay)) == set(TARGETS),
          "Main proof missing from replay")
    count = re.search(r"(?m)^LOADED modules=(\d+)$", replay)
    copies = re.search(r"(?m)^DUPLICATES identical=(\d+) additional=(\d+)$", replay)
    check(count and int(count[1]) == len(modules), "Incomplete module replay")
    check(copies and int(copies[2]) == len(re.findall(r"(?m)^ADDITIONAL ", replay)),
          "Incomplete duplicate audit")
    foundations = re.search(r"(?m)^FOUNDATIONS declarations=(\d+) axioms=#\[([^\]]+)\]$", replay)
    check(foundations and {v.strip() for v in foundations[2].split(",")} == ALLOWED,
          "Unexpected axiom in transitive declaration graph")
    return {"transitive_declarations": int(foundations[1]),
            "identical_copies": int(copies[1]), "additional_proofs": int(copies[2]),
            "modules": len(modules), "declarations": int(a[2]), "theorems": int(a[3]),
            "spec_declarations": int(spec[1]), "safe_replay": int(r[1]), "local_replay": int(full[1]),
            "execution_helpers": int(r[3]), "partial": int(full[2]), "unsafe": int(full[3]),
            "skipped_theorems": 0, "skipped_declarations": 0,
            "revised_spec_declarations": int(revised_spec[1]), "tv_spec_declarations": int(tv_spec[1]),
            "named_in_graph": len(reached[MAIN]), "named_in_tv_graph": len(reached[TV]),
            "named_in_either_graph": len(used), "named_separate": len(expected - used),
            "named_axiom_checks": len(expected), "required_checkpoints": len(required),
            "axioms": sorted(ALLOWED), "traces": traces}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sources-only", action="store_true", help="only verify hashes and imports")
    parser.add_argument("--fresh", action="store_true", help="require a clone without .lake")
    parser.add_argument("--skip-cache", action="store_true", help="skip downloading the Mathlib cache")
    parser.add_argument("--compact", action="store_true",
                        help="remove completed modules' generated setup files during a fresh build")
    args = parser.parse_args()
    os.chdir(ROOT)
    start = time.monotonic()
    if args.fresh:
        check(not os.path.lexists(ROOT / ".lake"), "--fresh requires no .lake directory")
    if args.compact:
        check(not os.path.lexists(BUILT), "--compact requires no pre-existing project build")
    mods, pkgs, key = inputs()
    if args.sources_only:
        return
    stamp = datetime.datetime.now(datetime.timezone.utc).strftime("%Y%m%dT%H%M%S.%fZ")
    out = ROOT / "verification" / stamp
    out.mkdir(parents=True)
    lean, lake = capture("lean", "--version"), capture("lake", "--version")
    print(lean, lake, sep="\n", flush=True)
    if not args.skip_cache:
        run(out, "cache", "lake", "--no-ansi", "exe", "cache", "get")
    check_dependencies(pkgs, out)
    prior = artifacts()
    check(not (args.fresh or args.compact) or not prior, "Found prebuilt project modules")
    run(out, "build", "lake", "--no-ansi", "--no-cache", "build", "NewtonI",
        trim=mods if args.compact else None)
    check(artifacts() == mods, "Build artifacts and sources differ")
    statement = run(out, "statement", "lake", "env", "lean", "audit/CheckStatement.lean")
    audit = run(out, "axioms", "lake", "env", "lean", "audit/Axioms.lean")
    paths = run(out, "paths", "lake", "env", "lean", "audit/DependencyPaths.lean")
    replay = run(out, "replay", "lake", "env", "lean", "--run", "audit/Replay.lean")
    result = validate(mods, statement, audit, replay, paths)
    check(inputs()[2] == key, "Sources changed during verification")
    result.update({"status": "PASS", "lean": lean, "lake": lake, "fresh": args.fresh,
                   "prior_local_oleans": len(prior), "sha256": key,
                   "libraries": dict(collections.Counter(name.split(".")[0] for name in mods)),
                   "elapsed_seconds": round(time.monotonic() - start, 1)})
    summary = json.dumps(result, indent=2, sort_keys=True)
    (out / "summary.json").write_text(summary + "\n", encoding="utf-8")
    print(summary)


if __name__ == "__main__":
    main()
