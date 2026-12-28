"""Isolated audit from source and the integer certificates.
Run with --lean to recompile the additional Lean audit statements.
All old reports stay outside the temporary computation tree."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import os,sys,shutil,subprocess
HERE=Path(__file__).resolve().parent
ROOT=HERE.parent

def need(t,*why):
    if not t:raise RuntimeError(why)
def digest(p):return sha256(p.read_bytes()).hexdigest()
def inputs():
    names={
        "transfer":"dense.json check_dense.py check_dense_pairs.py",
        "coupled":"weights.json check.py check_pairs.py check_global.py diagonal.py",
        "relative":"weights.json verify.py four.cpp",
        "incidence":"vectors.json check_local.py check_pairs.py check_global.py",
        "audit":"intdata.hpp torus.cpp cubes.cpp run.py adversarial.py aggregate.py empty_case.py lean_checks.py Algebra.lean Counts.lean Geometry.lean",
        "tools":"check.py blocks.py prove.py verify.py",
        "lean":"CubeSquare.lean CubeSquare/Faces.lean lake-manifest.json lean-toolchain lakefile.toml"
    }
    return [Path(folder)/n for folder,v in names.items() for n in v.split()]+[
        f.relative_to(ROOT) for f in sorted((HERE/"history").iterdir()) if f.is_file()]
def checks():
    return [
       ("transfer/check_dense.py","transfer/dense.txt"),
       ("transfer/check_dense_pairs.py","transfer/dense-pairs.txt"),
       ("coupled/check.py","coupled/checked.txt"),
       ("coupled/check_pairs.py","coupled/pairs.txt"),
       ("coupled/diagonal.py","coupled/diagonal.txt"),
       ("coupled/check_global.py","coupled/global.txt"),
       ("relative/verify.py","relative/verified.txt"),
       ("audit/run.py cubes","audit/cubes.txt"),
       ("audit/run.py torus","audit/torus.txt"),
       ("audit/empty_case.py","audit/empty_case.txt"),
       ("audit/adversarial.py","audit/adversarial.txt"),
       ("audit/aggregate.py","audit/aggregate.txt"),
       ("incidence/check_local.py","incidence/local.txt"),
       ("incidence/check_pairs.py","incidence/pairs.txt"),
       ("incidence/check_global.py","incidence/global.txt"),
       ("tools/blocks.py","verification/blocks.txt")]
def run(lean=False,compiler=None):
    fresh=inputs();hashes={str(p):digest(ROOT/p) for p in fresh}
    env=os.environ.copy()
    for k in ["PYTHONPATH","PYTHONHOME","LEAN_PATH","LEAN_SRC_PATH","LEAN_SYSROOT"]:
        env.pop(k,None)
    if (ROOT/"lean/.lake/packages/mathlib").is_dir():
        env.setdefault("PREP_LEAN_PROJECT",str(ROOT/"lean"))
    sequence=checks()+([("audit/lean_checks.py","audit/lean.txt")] if lean else [])
    log=[f"Inputs copied to a fresh directory: {len(fresh)}. No cached logs or solver outputs copied as inputs.",
         "The old matrices used solely for negative controls live under audit/history.",
         "Reports were recomputed before being compared with the originals."]
    with TemporaryDirectory(prefix="cube-replay-") as d:
        tmp=Path(d);(tmp/"verification").mkdir()
        for p in fresh:
            q=tmp/p;q.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(ROOT/p,q)
            need(digest(q)==hashes[str(p)],p,"staging")
        for command,out in sequence:
            out=Path(out)
            need(not (tmp/out).exists(),out,"pre-existing output")
            args=command.split()+["--record"]
            if compiler and args[0] in ("relative/verify.py","audit/run.py"):args+=["--compiler",compiler]
            print("Running",command,flush=True)
            step=subprocess.run([sys.executable,"-E","-s","-B","-X","utf8",*args],cwd=tmp,env=env,
                   stdin=subprocess.DEVNULL,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding="utf8",errors="replace")
            need(step.returncode==0,command,step.returncode,step.stdout[-2500:])
            new=(tmp/out).read_text(encoding="utf8")
            old=(ROOT/out).read_text(encoding="utf8")
            need(new==old,command,"different report",new[-1200:],old[-1200:])
            log.append("PASS "+command+" -> "+out.as_posix()+" UTF-8/LF SHA-256 "+sha256(new.encode("utf8")).hexdigest()+".")
        need(all(digest(ROOT/p)==hashes[str(p)]==digest(tmp/p) for p in fresh),"input changed")
    log.append(f"PASS. {len(sequence)} reports recomputed and matched. All source and data input hashes unchanged.")
    return "\n".join(log)+"\n"
if __name__=="__main__":
    p=ArgumentParser(description=__doc__);p.add_argument("--record",action="store_true");p.add_argument("--lean",action="store_true")
    p.add_argument("--compiler")
    a=p.parse_args()
    txt=run(a.lean,a.compiler);print(txt,end="")
    if a.record:
        need(a.lean,"use --lean to write the complete record")
        (HERE/"clean.txt").write_text(txt,encoding="utf8")
