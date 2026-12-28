"""Check the 4.02 lower bound after building the base hypercube development."""
import argparse, hashlib, json, os, re, shutil, subprocess, sys, tempfile
from pathlib import Path
from prove import ROOT,SRC,REV,PIN,require,environment
OUT=ROOT/".build/sharp"
GROUPS="Remainder Slack Table Local Trace Quadratic Energy Polynomial Projection Tangents Answer".split()
SOURCES=["CubeSharp/"+name for name in GROUPS]
TARGETS={"CubeSquare.Sharp.loss_bound","CubeSquare.Sharp.local_nonnegative",
         "CubeSquare.Sharp.energy","CubeSquare.Sharp.projected","CubeSquare.Sharp.integer_budget",
         "CubeSquare.Sharp.finite","CubeSquare.Sharp.four","CubeSquare.Sharp.all_large"}

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--dev",nargs="+")
    p.add_argument("--record",action="store_true")
    args=p.parse_args()
    if args.dev and args.record:
        p.error("No audit log from incomplete builds")
    plan=[m if m=="CubeSquare" else "CubeSharp/"+m for m in args.dev] if args.dev else SOURCES
    if not args.dev:
        require((ROOT/".build/flags/CubeFlags/Answer.olean").is_file(),"Run tools/prove.py and tools/flags.py first.")
    cmd,env=environment(not args.dev)
    env["LEAN_PATH"]=os.pathsep.join([str(OUT),str(ROOT/".build/flags"),env["LEAN_PATH"]])
    build=OUT
    if not args.dev:
        scratch=tempfile.TemporaryDirectory(prefix="clean-",dir=OUT.parent)
        build=Path(scratch.name)
        env["LEAN_PATH"]=os.pathsep.join([str(build),*env["LEAN_PATH"].split(os.pathsep)[1:]])
    notes=[f"Lean 4.36.0 {PIN}.",f"Mathlib {REV}. All dependency pins matched."]
    if not args.dev:
        files={f.relative_to(SRC).with_suffix("").as_posix() for f in (SRC/"CubeSharp").rglob("*.lean")}
        require(files==set(SOURCES),"Module list mismatch")
        notes.append("Empty initial extension directory. The two earlier proofs are built separately.")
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
    log=ROOT/"verification"/"sharp.txt"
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
