"""Replay a full source tree or the transitive imports of a named module."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile

root = Path(__file__).resolve().parent
src = root / "Lean"
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("modules", nargs="*")
parser.add_argument("--packages", type=Path, default=root / ".lake" / "packages")
args = parser.parse_args()
packages = args.packages.resolve()
lean = ["lean", "+" + (root / "lean-toolchain").read_text().strip()]
lib = Path(".lake/build/lib/lean")
if not (packages / "mathlib" / lib / "Mathlib.olean").exists():
    parser.error("Build mathlib or point --packages at the parent of the built mathlib directory.")
files = {p.stem: p for p in sorted(src.glob("*.lean"))}
if set(args.modules) - set(files):
    parser.error("Unknown module name.")
done = set()
audits = 0

def check(name):
    global audits
    if name in done:
        return
    path = files[name]
    data = path.read_bytes()
    s = data.decode("utf-8-sig")
    for dep in re.findall(r"^import\s+([\w.]+)", s, re.M):
        if dep in files:
            check(dep)
    if re.search(r"^\s*(axiom|unsafe|opaque)\b|\b(sorry|admit|native_decide|ofReduceBool)\b", s, re.M):
        raise SystemExit("Review declaration in " + name)
    print("Checking", name, flush=True)
    cmd = lean + ["-j2", "-R", str(src), "-o", str(build / (name + ".olean")), str(path)]
    p = subprocess.run(cmd, cwd=root, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                       encoding="utf-8", errors="replace")
    print(p.stdout, end="")
    if p.returncode or re.search(r"sorryAx|ofReduceBool|error:|warning:", p.stdout):
        raise SystemExit("Failed " + name)
    printed = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", p.stdout)
    count = len(printed) + len(re.findall(r"'[^']+' does not depend on any axioms", p.stdout))
    if count != len(re.findall(r"^\s*#print axioms ", s, re.M)):
        raise SystemExit("Unexpected axiom output in " + name)
    for theorem, axioms in printed:
        extra = set(re.split(r",\s*", axioms)) - {"propext", "Classical.choice", "Quot.sound"}
        if extra:
            raise SystemExit(f"Additional axioms in {theorem} {extra}")
    if data != path.read_bytes():
        raise SystemExit("Source changed while compiling " + name)
    print(hashlib.sha256(data).hexdigest(), path.name)
    done.add(name)
    audits += count

with tempfile.TemporaryDirectory(prefix="arith-") as tmp:
    build = Path(tmp)
    paths = [build] + [p / lib for p in sorted(packages.iterdir()) if (p / lib).is_dir()]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)), TEMP=tmp, TMP=tmp, TMPDIR=tmp)
    subprocess.run(lean + ["--version"], check=True, env=env, cwd=root)
    for module in args.modules or files:
        check(module)
print(f"Verified {len(done)} modules and {audits} explicit axiom checks.")
