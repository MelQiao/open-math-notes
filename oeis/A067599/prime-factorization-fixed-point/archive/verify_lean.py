"""Compile from source and replay the requested Lean module and its dependencies.

Use Lean 4.33.1 with LEAN_PATH pointing to the built formal-conjectures checkout
and its packages. See README.md. With no module specified, check the entire tree.
"""
import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parent
UPSTREAM = "OeisA67599.conjecture"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def build_order(target):
    paths = {p.stem: p for p in ROOT.glob("*.lean")}
    if target not in paths:
        raise ValueError(f"Unknown local module {target}")
    order = []
    active = set()

    def visit(name):
        if name in order:
            return
        if name in active:
            raise ValueError(f"Import cycle at {name}")
        active.add(name)
        source = paths[name].read_text()
        for dep in re.findall(r"^(?:public )?import\s+(\S+)", source, re.M):
            if dep in paths:
                visit(dep)
            elif not dep.startswith(("Mathlib.", "Lean.", "FormalConjectures.")):
                raise ValueError(f"Unrecognized import {dep} in {name}")
        active.remove(name)
        order.append(name)

    visit(target)
    if target == "Audit" and set(order) != set(paths):
        raise ValueError(f"Not imported by Audit: {sorted(set(paths)-set(order))}")
    return order


def audit(text):
    wanted = re.findall(r"^#print axioms (\S+)", (ROOT / "Audit.lean").read_text(), re.M)
    reports = dict(re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]", text))
    for name in re.findall(r"'([^']+)' does not depend on any axioms", text):
        reports[name] = ""
    for name in wanted:
        if name not in reports:
            raise ValueError(f"Missing axiom report for {name}")
        deps = {s.strip() for s in reports[name].split(",") if s.strip()}
        if name == UPSTREAM:
            print(f"Upstream declaration {name} uses {sorted(deps)}")
        elif not deps <= ALLOWED:
            raise ValueError(f"Unexpected axioms for {name}: {deps-ALLOWED}")
    if UPSTREAM not in wanted or len(set(wanted)) < 2:
        raise ValueError("Incomplete Audit.lean")
    print(f"Checked {len(set(wanted)-{UPSTREAM})} local axiom reports.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", nargs="?", default="Audit", help="local module name")
    parser.add_argument("--out", type=Path, help="empty build directory")
    parser.add_argument("--list", action="store_true", help="print the build plan only")
    args = parser.parse_args()
    order = build_order(args.target)
    if args.list:
        print("\n".join(order))
        return
    version = subprocess.check_output(["lean", "--version"], text=True)
    if "version 4.33.1," not in version:
        raise RuntimeError(f"Expected Lean 4.33.1, got {version.strip()}")
    print(version.strip())
    out = args.out.resolve() if args.out else Path(tempfile.mkdtemp(prefix="a67599-"))
    out.mkdir(parents=True, exist_ok=True)
    if any(out.iterdir()):
        raise ValueError(f"Use an empty output directory: {out}")
    env = os.environ.copy()
    if not env.get("LEAN_PATH"):
        raise RuntimeError("Set LEAN_PATH from the upstream Lake environment first.")
    env["LEAN_PATH"] = os.pathsep.join([str(out), env["LEAN_PATH"]])
    print(f"Build and log directory: {out}", flush=True)
    for i, name in enumerate(order, 1):
        stack = "131072" if name == "PairBound" else "65536"
        build = ["lean", "-j1", "-DElab.async=false", "-DwarningAsError=true",
                 "-s", stack, "-o", str(out / f"{name}.olean"), f"{name}.lean"]
        for step, command in [("build", build), ("replay", ["leanchecker", "--verbose", name])]:
            start = time.monotonic()
            log = out / f"{name}.{step}.log"
            print(f"[{i}/{len(order)}] {step} {name}", flush=True)
            with log.open("w") as stream:
                result = subprocess.run(command, cwd=ROOT, env=env, stdout=stream,
                                        stderr=subprocess.STDOUT)
            text = log.read_text()
            print(text, end="")
            result.check_returncode()
            if step == "build" and name == "Audit":
                audit(text)
            if step == "replay" and f"replaying {name}" not in text:
                raise RuntimeError(f"Missing replay confirmation in {log}")
            print(f"{time.monotonic()-start:.1f} seconds", flush=True)
    print(f"Compiled and replayed {len(order)} modules.")


if __name__ == "__main__":
    main()
