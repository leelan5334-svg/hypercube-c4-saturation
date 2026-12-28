"""Build the research proof with the pinned Lean and Mathlib, separately from the baseline."""
from __future__ import annotations
import argparse, hashlib, json, os, re, shutil, subprocess, sys, tempfile
from pathlib import Path
from verify import ROOT,SRC,REV,require,run

OUT=ROOT/".build/proof"
PIN="611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
GROUPS="""Faces Frame Parity Seed Repairs Ledger Perfect Bound Upper
Detour Cut Choice Loss Wedges Moments Lower Asymptotic
Cap Covers Coupon Mean Matrix Columns NearbyPowers Fit Palette Uniform""".split()
SOURCES=["CubeSquare"]+["CubeSquare/"+m for m in GROUPS]
TARGETS={"CubeSquare.saturated_of_paths","CubeSquare.free_iff","CubeSquare.construction_solved",
         "CubeSquare.scaled_construction","CubeSquare.explicit_upper","CubeSquare.equal_blocks",
         "CubeSquare.saturated_iff_detours","CubeSquare.Flow.charge_bound",
         "CubeSquare.lower_fraction","CubeSquare.asymptotic_lower","CubeSquare.limit_range",
         "CubeSquare.Coupon.neighbourhoods","CubeSquare.asymptotic_upper","CubeSquare.all_large"}

def environment(check=True):
    local=SRC if (SRC/".lake/packages/mathlib").is_dir() else SRC
    local=Path(os.getenv("PREP_LEAN_PROJECT",local)).resolve()
    exe="lean.exe" if os.name=="nt" else "lean"
    tool=Path.home()/".elan/toolchains/leanprover--lean4---v4.36.0/bin"/exe
    lean=str(tool) if tool.is_file() else shutil.which("lean")
    require(lean,"Lean 4.36.0 required.")
    libs=[str(OUT)]
    packages=json.loads((SRC/"lake-manifest.json").read_text(encoding="utf-8"))["packages"]
    if check:
        version=run([lean,"--version"],cwd=SRC)
        require("version 4.36.0," in version and PIN in version,version)
        require(next(p["rev"] for p in packages if p["name"]=="mathlib")==REV,"Wrong Mathlib")
    for p in packages:
        repo=local/".lake/packages"/p["name"]
        if check:
            require(run(["git","-C",str(repo),"rev-parse","HEAD"])==p["rev"],"Pin mismatch: "+p["name"])
        where=repo/".lake/build/lib/lean"
        if where.is_dir():
            libs.append(str(where))
    (OUT/"CubeSquare").mkdir(parents=True,exist_ok=True)
    return [lean,"-j2","-DwarningAsError=true"],dict(os.environ,LEAN_PATH=os.pathsep.join(libs))

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--dev",nargs="+")
    p.add_argument("--record",action="store_true")
    args=p.parse_args()
    if args.dev and args.record:
        p.error("No audit log from incomplete builds")
    plan=[m if m=="CubeSquare" else "CubeSquare/"+m for m in args.dev] if args.dev else SOURCES
    cmd,env=environment(not args.dev)
    build=OUT
    if not args.dev:
        scratch=tempfile.TemporaryDirectory(prefix="clean-",dir=OUT.parent)
        build=Path(scratch.name)
        env["LEAN_PATH"]=os.pathsep.join([str(build),*env["LEAN_PATH"].split(os.pathsep)[1:]])
    notes=[f"Lean 4.36.0 {PIN}.",f"Mathlib {REV}. All dependency pins matched."]
    if not args.dev:
        files={f.relative_to(SRC).with_suffix("").as_posix() for f in (SRC/"CubeSquare").rglob("*.lean")}
        require(files==set(SOURCES[1:]),"Module list mismatch")
        notes.append("Empty initial build directory. All local Lean modules compiled in order.")
    roots=[]
    for name in plan:
        src=SRC/(name+".lean")
        out=build/(name+".olean")
        out.parent.mkdir(parents=True,exist_ok=True)
        data=src.read_text(encoding="utf-8")
        require(not re.search(r"\b(sorry|admit|unsafe|native_decide|axiom|implemented_by)\b",data),f"Trust extension in {name}")
        notes.append(f"{name}.lean  sha256 {hashlib.sha256(src.read_bytes()).hexdigest()}")
        for root in re.findall(r"(?m)^#print axioms (\S+)$",data):
            roots.append(root if "." in root else "CubeSquare."+root)
        print("Compiling",name,flush=True)
        proc=subprocess.run([*cmd,"-o",str(out),name+".lean"],cwd=SRC,env=env,
                  text=True,encoding="utf-8",stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        if proc.stdout.strip():
            print(proc.stdout.strip(),flush=True)
            notes+=proc.stdout.strip().splitlines()
        if proc.returncode:
            raise SystemExit(proc.returncode)
    if args.dev: return
    require(TARGETS <= set(roots),"Missing main theorem")
    report=re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)","\n".join(notes))
    require(len(set(roots))==len(roots) and sorted(roots)==sorted(n for n,_ in report),"Audit list mismatch")
    for name,axioms in report:
        require(set(axioms.replace(","," ").split())<={"propext","Classical.choice","Quot.sound"},"Unverified proof "+name)
    notes.append(f"PASS. Rebuilt {len(plan)} modules and audited {len(roots)} declarations.")
    log=ROOT/"verification"/"proof.txt"
    result="\n".join(notes)+"\n"
    if args.record: log.write_text(result,encoding="utf-8")
    elif log.is_file(): require(log.read_text(encoding="utf-8")==result,"Log mismatch")
    for name in plan:
        dest=OUT/(name+".olean")
        dest.parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(build/(name+".olean"),dest)
    scratch.cleanup()
    print(notes[-1],flush=True)

if __name__=="__main__":
    main()
