#!/usr/bin/env python3
"""Pan Arabica Systems proof replay for order 67. No dependency downloads or uploads."""

import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import resource
import shlex
import shutil
import subprocess
import sys
import time

VERSION = "4.37.0-rc2"
REVISION = "97c12b4b3a30da846df0acb6ea9bedffa21428ea"
SOLUTION = "9f2ce82c3c28211e31692267b3abd3a8b8437265aa1e2dad52cd252d68b468ec"
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
ROOT = Path(__file__).resolve().parent
IMPORT = re.compile(r"^(?:public\s+)?(?:meta\s+)?import\s+(\w+)\s*$")
MODULE = re.compile(r"^[A-Za-z][A-Za-z0-9_]*$")
NAME = re.compile(r"^[A-Za-z][.A-Za-z0-9_']*$")


def require(cond, message):
    if not cond:
        raise RuntimeError(message)


def utc():
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


def digest(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for block in iter(lambda: f.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


def modules(root, directory=ROOT):
    """Local sources are flat Lean files with one import per line."""
    result, seen, active = [], set(), set()

    def visit(name):
        if name == "Mathlib" or name in seen:
            return
        require(MODULE.fullmatch(name), f"Invalid local module {name!r}")
        require(name not in active, f"Import cycle at {name}")
        active.add(name)
        path = directory / f"{name}.lean"
        for line in path.read_text(encoding="utf-8").splitlines():
            if m := IMPORT.fullmatch(line):
                visit(m.group(1))
            elif re.match(r"^(?:public\s+)?(?:meta\s+)?import\s", line):
                raise RuntimeError(f"Unsupported import in {path}: {line}")
        active.remove(name)
        seen.add(name)
        result.append(name)
    visit(root)
    return result


def verify_sources():
    manifest = ROOT / "SOURCE.SHA256"
    entries = {}
    for line in manifest.read_text(encoding="utf-8").splitlines():
        sha, name = line.split("  ", 1)
        require(Path(name).name == name and name not in entries, "Invalid checksum entry")
        require(digest(ROOT / name) == sha, f"Source checksum mismatch for {name}")
        entries[name] = sha
    require(entries.get("Solution.lean") == SOLUTION, "Unexpected upstream Solution.lean")
    print(f"Verified {len(entries)} file hashes. SOURCE.SHA256 has SHA-256 {digest(manifest)}")
    return entries


def package_paths(directory):
    """Use the selected Mathlib and transitive caches. Never call Lake or Git fetch."""
    roots = []
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    for dep in manifest["packages"]:
        name, rev = dep["name"], dep["rev"]
        package = directory / name
        require(package.is_dir(), f"Missing {package}")
        if (package / ".git").exists():
            got = subprocess.check_output(
                ["git", "-C", str(package), "rev-parse", "HEAD"], text=True).strip()
            require(got == rev, f"{name} expected {rev}, got {got}")
            status = "HEAD matches"
        else:
            status = "no Git metadata, trusted local cache"
        print(f"  {name} {rev} ({status})")
        lib = package / ".lake/build/lib/lean"
        if lib.is_dir():
            roots.append(str(lib))
    require((directory / "mathlib/.lake/build/lib/lean/Mathlib.olean").is_file(),
            "Mathlib cache absent. See REPLAY.md.")
    return roots


def text_list(path):
    return [s for line in path.read_text(encoding="utf-8").splitlines()
            if (s := line.split("#")[0].strip())]


def audit_text(entry, definitions, targets):
    require(targets, "No audit targets")
    for name in definitions + targets:
        require(NAME.fullmatch(name), f"Invalid declaration name {name!r}")
    lines = ["import " + entry, ""]
    lines.extend("#print " + name for name in definitions)
    lines.append("")
    lines.extend("#check @" + name for name in targets)
    lines.append("")
    lines.extend("#print axioms " + name for name in targets)
    return "\n".join(lines) + "\n"


def check_report(text, targets):
    for target in targets:
        m = re.search("'" + re.escape(target) +
                      r"' depends on axioms:\s*\[([^\]]*)\]", text)
        if not m:
            require(f"'{target}' does not depend on any axioms" in text,
                    f"Could not find axiom report for {target}")
            continue
        actual = {a.strip() for a in m.group(1).split(",") if a.strip()}
        require(actual.issubset(AXIOMS), f"Unexpected axiom dependency for {target}: {actual}")
    print(f"Axiom whitelisting passed for {len(targets)} audit targets.")


class Replay:
    def __init__(self, out, lean_dir, roots):
        self.out = out
        self.lib = self.out / "oleans"
        self.lib.mkdir()
        self.bin = lean_dir
        self.env = os.environ.copy()
        self.env.pop("LEAN_SYSROOT", None)
        self.env["PATH"] = str(lean_dir) + os.pathsep + self.env["PATH"]
        self.env["LEAN_PATH"] = os.pathsep.join([str(self.lib)] + roots)
        self.env["LEAN_NUM_THREADS"] = self.env["RAYON_NUM_THREADS"] = "1"
        self.env["LEAN_ABORT_ON_PANIC"] = "1"
        self.timings = []
        self.executables = set()
        print("LEAN_PATH=" + self.env["LEAN_PATH"])

    def run(self, command, *, cwd=ROOT, stdout=None, capture=False):
        command = [str(c) for c in command]
        cmd = self.bin / command[0]
        if cmd not in self.executables:
            print(f"Tool {cmd} SHA-256 {digest(cmd)}")
            self.executables.add(cmd)
        command[0] = str(cmd)
        output = "" if stdout is None else " > " + shlex.quote(str(stdout))
        print(f"\n{utc()}  {shlex.join(command)}{output}", flush=True)
        start = time.perf_counter()
        usage = resource.getrusage(resource.RUSAGE_CHILDREN)
        if stdout is None:
            result = subprocess.run(command, cwd=cwd, env=self.env,
                                    stdout=subprocess.PIPE if capture else None,
                                    text=True)
        else:
            with open(stdout, "xb") as f:
                result = subprocess.run(command, cwd=cwd, env=self.env, stdout=f)
        end_usage = resource.getrusage(resource.RUSAGE_CHILDREN)
        elapsed = time.perf_counter() - start
        user_s = end_usage.ru_utime - usage.ru_utime
        sys_s = end_usage.ru_stime - usage.ru_stime
        if capture:
            print(result.stdout, end="")
        print(f"  Exit {result.returncode}, wall {elapsed:.3f}s, user {user_s:.3f}s, "
              f"system {sys_s:.3f}s", flush=True)
        self.timings.append({
            "command": command, "cwd": str(cwd), "status": result.returncode,
            "wall_s": round(elapsed, 3), "user_s": round(user_s, 3), "sys_s": round(sys_s, 3)
        })
        (self.out / "timings.json").write_text(
            json.dumps(self.timings, indent=2) + "\n", encoding="utf-8")
        result.check_returncode()
        return result.stdout

    def build(self, order):
        info = self.run(["lean", "--version"], capture=True)
        require(VERSION in info and REVISION in info, "Lean version does not match")
        for i, module in enumerate(order, start=1):
            print(f"\n[{i}/{len(order)}] {module}.lean")
            self.run(["lean", "-j", "1", "-o", self.lib / f"{module}.olean", f"{module}.lean"])

    def audit(self, entry, definitions, targets):
        path = self.out / "CheckTargets.lean"
        path.write_text(audit_text(entry, definitions, targets), encoding="utf-8")
        report = self.run(["lean", "-j", "1", path.name], cwd=self.out, capture=True)
        (self.out / "audit.txt").write_text(report, encoding="utf-8")
        check_report(report, targets)

    def replay_export(self, entry, targets, kernels):
        exported = self.out / "proof.ndjson"
        self.run(["leanexport", entry, "--", *targets], stdout=exported)
        print(f"Export size {exported.stat().st_size} bytes, SHA-256 {digest(exported)}")
        config = self.out / "nanoda.json"
        config.write_text(json.dumps({
            "export_file_path": exported.name,
            "num_threads": 1,
            "stack_size_bytes": 134217728,
            "permitted_axioms": AXIOMS,
            "unpermitted_axiom_hard_error": True,
            "nat_extension": True,
            "string_extension": True,
            "pp_declars": targets,
            "pp_options": {"proofs": False, "width": 105},
            "pp_to_stdout": True,
            "print_success_message": True,
        }, indent=2) + "\n", encoding="utf-8")
        checks = {
            "lean": ["leanchecker", "--from-export", exported.name],
            "nanoda": ["nanoda_bin", config.name],
            "paranoid": ["leanchecker-paranoid", "--from-export", exported.name],
            "lean4lean": ["lean4lean", "--import", exported.name],
            "con-ron": ["con-ron", "--verified", "--jobs=1", exported.name],
            "con-leche": ["con-leche", "--verified", "--jobs=1", exported.name],
        }
        for name in (checks if kernels == "all" else kernels.split(",")):
            require(name in checks, f"Unknown kernel {name!r}")
            print(f"Checking the exported proof closure with {name}.")
            self.run(checks[name], cwd=self.out)
            print(f"Accepted by {name}.", flush=True)


def main():
    os.umask(0o077)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-bin", type=Path,
                        help="Lean toolchain bin directory. Otherwise use lean --print-prefix.")
    parser.add_argument("--packages", type=Path, default=ROOT / ".lake/packages",
                        help="directory containing the prepared Mathlib and dependency caches")
    parser.add_argument("--out", type=Path, default=ROOT / "replay-output",
                        help="new output directory for compiled files, audit and timing data")
    parser.add_argument("--entry", default="Minimax67")
    parser.add_argument("--audit", type=Path, default=ROOT / "theorems.txt")
    parser.add_argument("--definitions", type=Path, default=ROOT / "minimax-defs.txt")
    parser.add_argument("--kernels", default="none",
                        help="extra checks on the term export: lean,nanoda,paranoid,"
                             "lean4lean,con-ron,con-leche or all")
    parser.add_argument("--development", action="store_true",
                        help="allow editing local sources after packaging, skipping SOURCE.SHA256")
    args = parser.parse_args()
    start = time.perf_counter()
    print(f"Start {utc()} on {platform.platform()}")
    print(f"Python {platform.python_version()}, cwd {Path.cwd()}")
    print(shlex.join([sys.executable, *sys.argv]))
    if args.lean_bin is None:
        require(shutil.which("lean"), "Please select a toolchain using --lean-bin")
        prefix = subprocess.check_output(["lean", "--print-prefix"], cwd=ROOT, text=True)
        args.lean_bin = Path(prefix.strip()) / "bin"
    sources = None
    if args.development:
        print("DEVELOPMENT MODE. The packaged source checksums will not be checked.")
    else:
        sources = verify_sources()
    order = modules(args.entry)
    if sources is not None:
        for name in order:
            require(name + ".lean" in sources, f"Unmanifested source for {name}")
    print(f"Transitive import order ({len(order)} modules): " + " ".join(order))
    print("Dependency cache roots:")
    paths = package_paths(args.packages.resolve())
    targets = text_list(args.audit)
    definitions = text_list(args.definitions)
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    print("Fresh working directory", out)
    (out / "modules.txt").write_text("\n".join(order) + "\n")
    run = Replay(out, args.lean_bin.resolve(), paths)
    run.build(order)
    run.audit(args.entry, definitions, targets)
    if args.kernels != "none":
        run.replay_export(args.entry, targets, args.kernels)
    if sources is not None:
        require(verify_sources() == sources, "Source checksums changed during the run")
    print(f"End {utc()}. Passed in {time.perf_counter() - start:.3f}s.")


if __name__ == "__main__":
    main()
