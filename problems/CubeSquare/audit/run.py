"""Compile an independent native audit of the integer certificates."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import os,subprocess,shutil
ROOT=Path(__file__).resolve().parent
def build(name,tmp,compiler=None):
    src=ROOT/(name+".cpp")
    exe=tmp/(name+(".exe" if os.name=="nt" else ""))
    cc=compiler or next((shutil.which(x) for x in ("g++","clang++","cl") if shutil.which(x)),None)
    if cc and Path(cc).stem.lower()!="cl":
        cmd=[cc,"-O3","-std=c++17","-Wall","-Wextra",str(src),"-o",str(exe)]
    elif cc:
        cmd=[cc,"/nologo","/std:c++17","/O2","/EHsc","/W4",str(src),"/Fe:"+str(exe)]
    elif os.name=="nt":
        setups=list((Path(os.environ.get("ProgramFiles",r"C:\Program Files"))/"Microsoft Visual Studio").glob("*/*/VC/Auxiliary/Build/vcvars64.bat"))
        if not setups:raise OSError("C++17 compiler required")
        for p in [src,ROOT/"intdata.hpp"]:shutil.copyfile(p,tmp/p.name)
        cmdfile=tmp/"setup.cmd"
        cmdfile.write_text('@echo off\ncall "'+str(setups[0])+'" >nul\nif errorlevel 1 exit /b 1\ncl.exe /nologo /std:c++17 /O2 /EHsc /W4 '+src.name+'\n',encoding="ascii")
        cmd=["cmd.exe","/d","/c","setup.cmd"]
    else:raise OSError("C++17 compiler required")
    subprocess.run(cmd,check=True,cwd=tmp)
    return exe
def run(name,paths,compiler=None,record=False):
    report=[]
    files=[ROOT/"intdata.hpp",ROOT/(name+".cpp"),*paths]
    for p in files:report.append(f"{p.parent.name}/{p.name} SHA-256 {sha256(p.read_bytes()).hexdigest()}.")
    with TemporaryDirectory(prefix="cube-audit-") as d:
        tmp=Path(d);exe=build(name,tmp,compiler)
        opts={"creationflags":subprocess.BELOW_NORMAL_PRIORITY_CLASS} if os.name=="nt" else {}
        with subprocess.Popen([str(exe),*map(str,paths)],cwd=tmp,stdout=subprocess.PIPE,text=True,encoding="utf8",**opts) as proc:
            for line in proc.stdout:print(line,end="",flush=True);report.append(line.strip())
        if proc.returncode:raise SystemExit(proc.returncode)
    output="\n".join(report)+"\n"
    f=ROOT/(name+".txt")
    if record:f.write_text(output,encoding="utf8")
    elif f.is_file() and f.read_text(encoding="utf8")!=output:raise ArithmeticError("replay differs")
if __name__=="__main__":
    p=ArgumentParser(description=__doc__);p.add_argument("--record",action="store_true");p.add_argument("--compiler")
    p.add_argument("name",choices=["torus","cubes"])
    a=p.parse_args()
    paths=[ROOT.parent/"relative/weights.json"]
    if a.name=="cubes":paths+=[ROOT.parent/"transfer/dense.json",ROOT.parent/"coupled/weights.json"]
    run(a.name,paths,a.compiler,a.record)
