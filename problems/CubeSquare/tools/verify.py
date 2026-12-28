"""Offline checks for a single starter project. Does not attempt the research question."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "lean"
REV = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
report = []


def require(value, message):
    if not value:
        raise RuntimeError(message)


def say(message):
    print(message, flush=True)
    report.append(message)


def run(cmd, cwd=ROOT, env=None):
    proc = subprocess.run(cmd, cwd=cwd, env=env, text=True, encoding="utf-8",
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    require(proc.returncode == 0, proc.stdout)
    return proc.stdout.strip()


def check_sources():
    folder = ROOT / "references"
    records = json.loads((folder / "sources.json").read_text(encoding="utf-8"))
    require(len(records) >= 3, "Incomplete references")
    for info in records:
        data = (folder / "raw" / info["file"]).read_bytes()
        digest = hashlib.sha256(data).hexdigest()
        require(data.startswith(b"%PDF") and len(data) == info["bytes"]
                and digest == info["sha256"], "Source mismatch: " + info["file"])
        say(f'{info["file"]}  {info["pages"]} pages  SHA256 {digest}')


def check_lean():
    manifest = json.loads((SRC / "lake-manifest.json").read_text(encoding="utf-8"))
    packages = manifest["packages"]
    require({p["name"]: p["rev"] for p in packages}.get("mathlib") == REV, "Wrong Mathlib")
    default = SRC if (SRC / ".lake/packages/mathlib").exists() else SRC
    local = Path(os.getenv("PREP_LEAN_PROJECT", default)).resolve()
    exe = "lean.exe" if os.name == "nt" else "lean"
    tool = Path.home() / ".elan/toolchains/leanprover--lean4---v4.36.0/bin" / exe
    lean = str(tool) if tool.is_file() else shutil.which("lean")
    require(lean, "Lean 4.36.0 required")
    version = run([lean, "--version"], cwd=SRC)
    require("version 4.36.0," in version, version)
    say(version)
    libs = []
    for package in packages:
        repo = local / ".lake/packages" / package["name"]
        require(repo.is_dir(), "Missing package. Set PREP_LEAN_PROJECT. " + str(repo))
        require(run(["git", "-C", str(repo), "rev-parse", "HEAD"]) == package["rev"],
                "Unexpected package revision: " + package["name"])
        lib = repo / ".lake/build/lib/lean"
        if lib.is_dir():
            libs.append(str(lib))
    say(f"Checked all {len(packages)} package revisions. Mathlib {REV}.")
    src = SRC / (ROOT.name + ".lean")
    data = src.read_text(encoding="utf-8")
    require(not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by)\b", data),
            "Unexpected placeholder or trust extension")
    say(src.name + "  SHA256 " + hashlib.sha256(src.read_bytes()).hexdigest())
    out = ROOT / ".build"
    out.mkdir(exist_ok=True)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(libs))
    results = run([lean, "-j2", "-DwarningAsError=true", "-o", str(out / (src.stem + ".olean")),
                   src.name], cwd=SRC, env=env)
    say(results)
    names = re.findall(r"^theorem\s+(\w+)", data, re.M)
    expected = {ROOT.name + "." + name for name in names}
    actual = set(re.findall(r"'([^']+)'\s+(?:depends on axioms:|does not depend on any axioms)", results))
    require(expected and expected == actual, "Missing or unexpected declarations in audit")
    for block in re.findall(r"depends on axioms:\s*\[([^\]]*)\]", results):
        used = set(re.sub(r"\s+", "", block).split(","))
        require(used <= {"propext", "Classical.choice", "Quot.sound"}, "Unexpected axioms")
    require("sorryAx" not in results, "Unverified dependency")
    say(f"PASS {len(expected)} starter lemmas. Research targets are definitions only.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true")
    parser.add_argument("--checks-only", action="store_true")
    args = parser.parse_args()
    require(not (args.record and args.checks_only), "Only record complete runs")
    say(ROOT.name + "  Python " + sys.version.split()[0])
    check_sources()
    say(run([sys.executable, "-B", "-X", "utf8", "tools/check.py"]))
    if not args.checks_only:
        check_lean()
    if args.record:
        (ROOT / "verification").mkdir(exist_ok=True)
        (ROOT / "verification/preparation.txt").write_text("\n".join(report) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
