"""Rebuild one proof from source over the pinned Mathlib cache. Run via lake env."""
from __future__ import annotations

import concurrent.futures as futures
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
MATHLIB = "c44e0c8ee63ca166450922a373c7409c5d26b00b"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
PROJECTS = {"lean": 185, "finite-block": 122}


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def pins(folder, checkouts=False):
    expected = PROJECTS[folder.name]
    rows = (folder / "SHA256SUMS").read_text().splitlines()
    for row in rows:
        digest, name = row.split(maxsplit=1)
        path = folder / name
        require(hashlib.sha256(path.read_bytes()).hexdigest() == digest, f"Changed file: {path}")
    require((folder / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.19.0", "Lean pin changed")
    manifest = (folder / "lake-manifest.json").read_bytes()
    require(manifest == (ROOT / "lean/lake-manifest.json").read_bytes(), "Manifests differ")
    deps = {p["name"]: p["rev"] for p in json.loads(manifest)["packages"]}
    require(len(deps) == 9 and deps["mathlib"] == MATHLIB, "Dependency pins changed")
    for name, rev in deps.items():
        require(re.fullmatch("[0-9a-f]{40}", rev), f"Invalid pin for {name}")
        if checkouts:
            dep = folder / ".lake/packages" / name
            head = subprocess.check_output(["git", "-C", str(dep), "rev-parse", "HEAD"], text=True).strip()
            require(head == rev, f"Wrong checkout for {name}")
            print("PIN", name, head, flush=True)
    graph = {}
    if folder.name == "lean":
        names = ["Shifts"] + ["Shifts." + f.stem for f in sorted((folder / "Shifts").glob("*.lean"))]
    else:
        names = (folder / "BUILD_ORDER.txt").read_text().splitlines()
    require(len(set(names)) == len(names) == expected, f"Wrong source count for {folder.name}")
    for name in names:
        file = folder / (name.replace(".", "/") + ".lean")
        code = file.read_text("utf-8-sig")
        imports = set(re.findall(r"^import\s+([\w.]+)", code, re.M))
        graph[name] = imports.intersection(names)
        require(not re.search(r"^\s*(?:sorry|admit|axiom|sorryAx)\b", code, re.M), f"Proof placeholder in {file}")
    pending = ["Shifts" if folder.name == "lean" else "A2A3FiniteBlockCarrierType"]
    seen = set()
    while pending:
        name = pending.pop()
        if name not in seen:
            seen.add(name)
            pending.extend(graph[name] - seen)
    require(seen == set(names), f"Unreachable sources: {set(names) - seen}")
    print(f"{folder.name}: {len(rows)} source hashes, {len(seen)} modules in the endpoint graph.", flush=True)
    return graph


def read_axioms(output, names):
    entries = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", output)
    require(len(entries) == len(names) and {n for n, _ in entries} == set(names), "Missing or extra axiom reports")
    for name, deps in entries:
        require({s.strip() for s in deps.split(",")} == AXIOMS, f"Unexpected axioms for {name}: {deps}")
    print(f"{len(names)} named axiom checks passed.", flush=True)


def rebuild(folder):
    graph = pins(folder, checkouts=True)
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    print(version, flush=True)
    require("version 4.19.0" in version and "6caaee842e94" in version, "Unexpected Lean build")
    logs = ROOT / "build-logs" / folder.name
    logs.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory() as fresh:
        out = Path(fresh)
        env = dict(os.environ)
        env["LEAN_PATH"] = os.pathsep.join([str(out), env["LEAN_PATH"]])
        env["LEAN_NUM_THREADS"] = "2"
        require(not list(out.rglob("*.olean")), "Nonempty compilation directory")

        def lean(*args):
            proc = subprocess.run(["lean", "-s65536", *args], cwd=folder, env=env,
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            text = proc.stdout.decode("utf-8").replace("\r\n", "\n")
            if proc.returncode != 0 or "declaration uses 'sorry'" in text or "sorryAx" in text:
                raise RuntimeError("Lean failed: " + " ".join(args) + "\n" + text)
            return text

        def compile_module(name):
            relative = name.replace(".", "/")
            obj = out / (relative + ".olean")
            obj.parent.mkdir(parents=True, exist_ok=True)
            response = lean("-o", str(obj), relative + ".lean")
            require(obj.is_file(), f"Missing object for {name}")
            return response

        todo, running, done = dict(graph), {}, set()
        workers = max(1, int(env.get("JOBS", "2")))
        with futures.ThreadPoolExecutor(max_workers=workers) as pool:
            while todo or running:
                for name in list(todo):
                    if len(running) >= workers:
                        break
                    if todo[name] <= done:
                        running[pool.submit(compile_module, name)] = name
                        del todo[name]
                require(running, "Cyclic module dependency")
                for job in futures.wait(running, return_when=futures.FIRST_COMPLETED).done:
                    name = running.pop(job)
                    message = job.result()
                    if message.strip():
                        print(message.rstrip())
                    done.add(name)
                    print(f"OK {len(done)}/{len(graph)} {name}", flush=True)
        require(len(list(out.rglob("*.olean"))) == len(graph), "Incomplete build")
        if folder.name == "lean":
            audit = lean("Audit.lean")
            names = re.findall(r"^#print axioms (\S+)", (folder / "Audit.lean").read_text(), re.M)
            require(len(names) == 16, "Expected 16 core checks")
            require({"Shifts.two_bilateral_shifts", "Shifts.rosenthal_prescribed_bilateral",
                     "Shifts.fixed_shift_threshold"} <= set(names), "Missing a paper theorem")
            result = lean("--run", "KernelReplay.lean")
            (logs / "kernel.txt").write_text(result)
            print(result)
            require(result.splitlines() == (folder / "KernelReplay.txt").read_text().splitlines(),
                    "Kernel replay differs from the reference")
        else:
            checks = (folder / "ISOLATED-ENDPOINT-REPLAY.txt").read_text()
            names = re.findall(r"^(Shifts\.[\w.]+):", checks, re.M)
            require(len(names) == 19 and "Shifts.A2A3FiniteBlockCarrierType.finite_block_separation_separable" in names,
                    "Expected 19 finite-block checks including the endpoint")
            audit_file = out / "Check.lean"
            audit_file.write_text("import A2A3FiniteBlockCarrierType\n" + "".join("#print axioms " + n + "\n" for n in names))
            audit = lean("--root=" + str(out), str(audit_file))
        print(audit, flush=True)
        (logs / "audit.txt").write_text(audit)
        read_axioms(audit, names)


if __name__ == "__main__":
    if sys.argv[1:] == ["--sources"]:
        for project in PROJECTS:
            pins(ROOT / project)
    else:
        require(Path.cwd().resolve() in {ROOT / p for p in PROJECTS}, "Run from lean/ or finite-block/ using lake env")
        rebuild(Path.cwd().resolve())
