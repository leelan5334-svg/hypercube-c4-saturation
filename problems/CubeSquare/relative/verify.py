"""Verify the relative average-degree certificate. Requires Python >=3.10
and a C++17 compiler. All proof arithmetic is integral or rational.
"""
from array import array
from argparse import ArgumentParser
from fractions import Fraction as Q
from functools import lru_cache
from hashlib import sha256
from itertools import product, permutations, combinations
from pathlib import Path
from tempfile import TemporaryDirectory
import json,os,shutil,subprocess,sys

HERE=Path(__file__).resolve().parent
WEIGHTS=HERE/"weights.json"
def need(x,*why):
    if not x:raise ArithmeticError(why)
def unique(obj):
    need(len(dict(obj))==len(obj),"duplicate key")
    return dict(obj)
def read(p=WEIGHTS):
    return json.loads(p.read_bytes(),object_pairs_hook=unique)
def dot(v,w):
    need(len(v)==len(w),"dimensions")
    return sum(a*b for a,b in zip(v,w))
def inspect(V,cap):
    need(len({len(v) for v in V.values()})==1,"dimensions")
    for v in V.values():
        need(v and all(type(w) is int for w in v),"vector elements")
    bound=max(dot(v,v) for v in V.values())
    need(bound<=cap,"squared norm",bound,cap)
    return bound
def pack(x):return ''.join(map(str,x))

DIR=(1,2,4)
EDGES=[(x,x^i) for x in range(8) for i in DIR if not x&i]
def edge(x,y):return EDGES.index((min(x,y),max(x,y)))
def permutations3():
    for p in permutations(DIR):
        for v in range(8):
            f=[v^sum(a for j,a in zip(DIR,p) if j&x) for x in range(8)]
            yield [edge(f[x],f[y]) for x,y in EDGES]
maps3=list(permutations3())
def price3(prices):
    Y=[0]*4096;masks=[]
    faces=[sum(1<<i for i,(x,y) in enumerate(EDGES) if x&k==y&k==v) for k in DIR for v in (0,k)]
    need(len(faces)==6 and all(m.bit_count()==4 for m in faces),"faces")
    used=set()
    for mask in range(4096):
        if any((mask&q)==q for q in faces):continue
        on=[k for k in range(12) if mask>>k&1]
        best=min(sum(1<<p[k] for k in on) for p in maps3)
        v=prices[str(best)]
        need(type(v) is int and abs(v)<=10**16,"price",best)
        used.add(str(best));Y[mask]=v;masks.append(mask)
    need(len(masks)==2902 and len(used)==99 and used==set(prices),"price coverage")
    need(Y[0]==0,"empty price")
    return Y,masks
def check3(weights,Y,masks):
    theta=Q(*weights['theta']);W=weights['scale']**2
    need(theta==Q(59841,100000) and W==10**14,"claimed parameters")
    V=weights["v3"];need(len(V)==3,"types")
    cap=max(inspect(t,50*W) for t in V)
    @lru_cache(None)
    def val(r,l,m,f,h):
        if not (l or m):return 0
        def rev(u):return (u[1],u[0],u[2],u[4],u[3])
        if not l:l,m,f,h=m,l,rev(f),rev(h)
        t=V[0 if r else (1 if m else 2)]
        v=dot(t[pack(f)],t[pack(h)])
        if m:v+=dot(t[pack(rev(f))],t[pack(rev(h))])
        else:v*=2
        return v
    rows=[[(edge(x,x^j),edge(y,y^j),edge(x^j,y^j),x^j,y^j) for j in DIR if j!=x^y] for x,y in EDGES]
    cases=0;best=None
    for mask in masks:
        E=[(mask>>i)&1 for i in range(12)]
        opts=[(0,1)]*8
        for e,(x,y) in zip(E,EDGES):
            if e:opts[x]=opts[y]=(1,)
        for active in product(*opts):
            rhs=Y[mask]
            for i,(x,y) in enumerate(EDGES):
                flags=[(E[a],E[b],E[c],active[z],active[w]) for a,b,c,z,w in rows[i]]
                rhs+=val(E[i],active[x],active[y],*flags)
            margin=(3*W*sum(active)-rhs)*theta.numerator-2*W*sum(E)*theta.denominator
            need(margin>=0,"three-cube",mask,active,margin)
            cases+=1
            if sum(active) and (best is None or margin<best):best=margin
    return [f"PASS. {len(masks)} square-free masks and {cases} labelled support choices. {len(weights['price'])} face prices.",
            f"Squared norm bound for edge flags {Q(cap,W)}. Nonempty minimum after clearing denominators {best}."]

def valid(b,s):
    u=s&15;f=s>>4
    if b==15 or f==15:return False
    for i in range(4):
        if (b>>i&1) and (f>>i&1) and (u>>i&1) and (u>>((i+1)%4)&1):return False
    return True
def dihedral():
    for start,step in product(range(4),[1,-1]):
        p=[(start+i*step)%4 for i in range(4)]
        q=[p[i] if step==1 else p[(i+1)%4] for i in range(4)]
        def apply(m,k):return sum((m>>v&1)<<i for i,v in enumerate(k))
        yield ([apply(b,q) for b in range(16)],[apply(s,p)+16*apply(s>>4,q) for s in range(256)])
def check4table(V,W):
    # All label choices for one root are identified by rotations and reflections.
    # Verify that every possible identification gives exactly the same dot products.
    G=array("q",[0])*(1<<20)
    kap={};cap=0;coverage=0
    need(set(V)=={"0","1","3","5","7"},"root masks")
    for name,T in V.items():
        b=int(name)
        keys=[s for s in range(256) if valid(b,s) and (b or s)]
        need(set(T)==set(map(str,keys)),"extension flags")
        cap=max(cap,inspect(T,10*W));X=[[0]*256 for _ in range(256)]
        for i,s in enumerate(keys):
            for t in keys[:i+1]:
                X[s][t]=X[t][s]=dot(T[str(s)],T[str(t)])
        kap[b]=X
    moves=list(dihedral())
    for b in range(15):
        rep=min(p[b] for p,f in moves)
        ids=[f for p,f in moves if p[b]==rep]
        good=[s for s in range(256) if valid(b,s)]
        for s in good:
            for t in good:
                val=kap[rep][ids[0][s]][ids[0][t]]
                for f in ids[1:]:need(val==kap[rep][f[s]][f[t]],"noninvariant Gram matrix",b,s,t)
                G[b+16*s+4096*t]=val
                coverage+=1
    need(G[0]==0 and G.itemsize==8 and cap<=10**16,"four-face table")
    return G,[f"PASS. All dihedral alignments agree on {coverage} rooted flag pairs. Squared norm bound {Q(cap,W)}."]
def compile_cpp(tmp,compiler=None):
    src=HERE/"four.cpp";exe=tmp/("four.exe" if os.name=="nt" else "four")
    program=compiler or next((shutil.which(s) for s in ["g++","clang++","cl"] if shutil.which(s)),None)
    if program and Path(program).stem.lower()!="cl":
        cmd=[program,"-O3","-std=c++17",str(src),"-o",str(exe)]
    elif program:
        cmd=[program,"/nologo","/EHsc","/std:c++17","/O2",str(src),"/Fe:"+str(exe)]
    elif os.name=="nt":
        home=Path(os.environ.get("ProgramFiles",r"C:\Program Files"))/"Microsoft Visual Studio"
        setup=next(iter(home.glob("*/Community/VC/Auxiliary/Build/vcvars64.bat")),None)
        if not setup:raise RuntimeError("Please use a C++17 compiler prompt or --compiler")
        # Only compiler setup and compilation run in this temporary directory.
        shutil.copyfile(src,tmp/"four.cpp")
        (tmp/"compile.cmd").write_text('@echo off\ncall "'+str(setup)+'" >nul\nif errorlevel 1 exit /b 1\ncl.exe /nologo /EHsc /O2 /std:c++17 four.cpp\n',encoding="ascii")
        cmd=["cmd.exe","/d","/c","compile.cmd"]
    else:raise RuntimeError("C++17 compiler required")
    proc=subprocess.run(cmd,cwd=tmp,capture_output=True)
    need(proc.returncode==0 and exe.is_file(),proc.stdout[-1500:],proc.stderr[-1500:])
    return exe
def evaluate(Y,G,tmp,exe):
    f=tmp/"integer-tables.bin"
    with f.open("wb") as o:
        array("q",Y).tofile(o);G.tofile(o)
    p=subprocess.run([str(exe),str(f)],cwd=tmp,capture_output=True)
    need(p.returncode==0,"four-cube",p.stdout,p.stderr)
    return p.stdout.decode("ascii").strip().splitlines()
def audit(compiler=None):
    weights=read();Y,masks=price3(weights['price'])
    lines=[f"Weights SHA-256 {sha256(WEIGHTS.read_bytes()).hexdigest()}.","Target theta <= 59841/100000."]
    lines+=check3(weights,Y,masks)
    G,out=check4table(weights["v4"],weights["scale"]**2);lines+=out
    with TemporaryDirectory(prefix="cube-") as d:
        tmp=Path(d);lines+=evaluate(Y,G,tmp,compile_cpp(tmp,compiler))
    return lines
def main():
    p=ArgumentParser(description=__doc__);p.add_argument("--record",action="store_true");p.add_argument("--compiler")
    a=p.parse_args();txt="\n".join(audit(a.compiler))+"\n"
    print(txt,end="")
    f=HERE/"verified.txt"
    if a.record:f.write_text(txt,encoding="utf8")
    elif f.exists():need(f.read_text(encoding="utf8")==txt,"record differs")
if __name__=='__main__':main()
