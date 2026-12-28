"""Re-check the scalar and structural audit in a fresh Lean build tree.
No previous local object files are on LEAN_PATH. Mathlib uses the project pins."""
from pathlib import Path
from tempfile import TemporaryDirectory
from fractions import Fraction as Q
from hashlib import sha256
from argparse import ArgumentParser
import json,re,sys,shutil,subprocess,os

HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
sys.path.insert(0,str(ROOT/"tools"))
from prove import environment,PIN,REV,require

def run():
    cmd,env=environment(True)
    require(env["LEAN_PATH"].split(os.pathsep)[0]==str(ROOT/".build/proof"),"wrong project root")
    # These are the only two imports taken from the project's graph library.
    files=[ROOT/"lean/CubeSquare.lean",ROOT/"lean/CubeSquare/Faces.lean",
           HERE/"Geometry.lean",HERE/"Counts.lean",HERE/"Algebra.lean"]
    names=["CubeSquare.lean","CubeSquare/Faces.lean","Geometry.lean","Counts.lean","Algebra.lean"]
    require(sha256(files[0].read_bytes()).hexdigest()=="3f2ff7b74c8e0404b80b3fc2cf2b11135a7c303f62de89476e5d31bcf7339855","starter changed")
    data=json.loads((ROOT/"transfer/dense.json").read_bytes())
    source=files[-1].read_text(encoding="utf8")
    rows=re.findall(r"\(h\d : (\d+)/(\d+) \+ (\d+)/(\d+)\*f ≤ z\)",source)
    require(len(rows)==len(data["lines"])==8,"expected eight hypotheses")
    scale=data["scale"]**2
    for r,obj in zip(rows,data["lines"]):
        n,d,s,t=map(int,r)
        require(Q(n,d)==Q(obj["b"],scale) and Q(s,t)==Q(obj["z"],scale),"wrong line in Lean")
    require([Q(data[k],scale) for k in ("alpha","beta","g")]==[Q(38,25),Q(1,2),Q(205379,50000)],"constants")
    result=[f"Lean {PIN}. Mathlib {REV}.","PASS. Starter SHA-256 and all 16 rational line coefficients match.",
            "Fresh directory. Only pinned package objects retained. No local proof object reused."]
    total=0
    with TemporaryDirectory(prefix="audit-",dir=ROOT/".build") as d:
        temp=Path(d)
        env["LEAN_PATH"]=os.pathsep.join([str(temp),*env["LEAN_PATH"].split(os.pathsep)[1:]])
        env["LEAN_NUM_THREADS"]="1"
        for f,name in zip(files,names):
            p=temp/name;p.parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(f,p)
            data=p.read_text(encoding="utf8")
            require(not re.search(r"\b(sorry|admit|unsafe|native_decide|axiom|implemented_by)\b",data),"trust extension")
            result.append(f"{name} SHA-256 {sha256(p.read_bytes()).hexdigest()}.")
            print("Compiling",name,flush=True)
            r=subprocess.run([*cmd,"-o",str(p.with_suffix(".olean")),name],cwd=temp,env=env,
                       text=True,encoding="utf8",stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            require(r.returncode==0,r.stdout)
            require("sorryAx" not in r.stdout,"unfinished proof")
            found=re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",r.stdout)
            for n,axs in found:
                require(set(axs.replace(","," ").split())<={"propext","Classical.choice","Quot.sound"},"axioms")
            if f.parent==HERE:
                roots=re.findall(r"^#print axioms (\S+)$",data,re.M)
                require(sorted(roots)==sorted(q for q,a in found),"audit list")
                total+=len(roots)
                result.extend(r.stdout.strip().splitlines())
    require(total==19,"wrong audit count")
    result.append(f"PASS. {total} structural and algebraic declarations. No claim of a complete formal proof of the 4.10758 result.")
    return "\n".join(result)+"\n"
if __name__=="__main__":
    p=ArgumentParser(description=__doc__);p.add_argument("--record",action="store_true");a=p.parse_args()
    s=run();print(s,end="")
    f=HERE/"lean.txt"
    if a.record:f.write_text(s,encoding="utf8")
    elif f.is_file():require(s==f.read_text(encoding="utf8"),"changed proof report")
