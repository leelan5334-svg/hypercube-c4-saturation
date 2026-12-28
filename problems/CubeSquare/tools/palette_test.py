"""Independent checks of open-neighbourhood colourings, including the 896-bit example."""
from itertools import product
from pathlib import Path
from random import Random
from functools import lru_cache
import argparse

ROOT=Path(__file__).resolve().parents[1]

def insist(ok, what):
    if not ok:
        raise ValueError(what)

def digits(x):
    return (x%3, x//3%3, x//9)

def elt(a,b,c):
    return a%3+3*(b%3)+9*(c%3)

@lru_cache(None)
def plus(x,y):
    a,b,c=digits(x)
    u,v,w=digits(y)
    return elt(a+u,b+v,c+w)

@lru_cache(None)
def times(x,y):
    # GF(27) = GF(3)[z]/(z^3-z-1). Its prime subfield uses the same operations.
    a,b,c=digits(x)
    u,v,w=digits(y)
    t=b*w+c*v
    s=c*w
    return elt(a*u+t,a*v+b*u+t+s,a*w+b*v+c*u+s)

def vector(q,r):
    return [(0,)*i+(1,)+v for i in range(r) for v in product(range(q),repeat=r-1-i)]

def colour(q,r,k):
    D=1<<(q-1).bit_length()
    dirs=vector(q,r)
    mult=1<<k
    n=len(dirs)*D
    table=[[tuple(times(y,u) for u in v) for y in range(q)] for v in dirs]
    def evaluate(bits):
        byblock=[0]*len(dirs)
        folded=0
        while bits:
            bit=bits & -bits
            idx=bit.bit_length()-1
            row,col=divmod(idx,mult)
            folded^=col
            block,inside=divmod(row,D)
            byblock[block]^=inside
            bits-=bit
        answer=[0]*r
        for j,target in enumerate(byblock):
            vv=table[j][target%q]
            for t in range(r):
                answer[t]=plus(answer[t],vv[t])
        return (*answer,folded)
    return n*mult,q**r*mult,evaluate

def run():
    out=[]
    def say(s):
        out.append(s)
        print(s,flush=True)
    rand=Random(20261228)
    for q in (3,27):
        insist(all(len({times(a,b) for b in range(q)})==q for a in range(1,q)),q)
        for a,b,c in product(range(q),repeat=3):
            insist(times(a,plus(b,c))==plus(times(a,b),times(a,c)),"distributivity")
            insist(times(a,times(b,c))==times(times(a,b),c),"associativity")
    say("PASS. Verified multiplication in GF(3) and GF(27) by enumeration.")
    total=0
    for q,r,k,trials in ((3,1,0,0),(3,1,1,0),(3,2,0,0),(3,2,2,32),(3,3,1,12),(27,2,0,3)):
        n,c,f=colour(q,r,k)
        points=range(1<<n) if not trials else [0,(1<<n)-1]+[rand.getrandbits(n) for _ in range(trials)]
        for x in points:
            observed={f(x^(1<<j)) for j in range(n)}
            insist(len(observed)==c and f(x) in observed,(q,r,k,x))
        total+=n*len(points)
        say(f"q={q:2}  r={r}  k={k}  length={n:3}  colours={c:3}  "
            f"{'sampled' if trials else 'all'} vertices={len(points)}")
    say(f"PASS. {total} single-bit perturbations. All tested open neighbourhoods see all colours.")
    return "\n".join(out)+"\n"

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--record",action="store_true")
    args=p.parse_args()
    text=run()
    file=ROOT/"verification/palette.txt"
    if args.record:
        file.write_text(text,encoding="utf-8")
    elif file.is_file():
        insist(text==file.read_text(encoding="utf-8"),"Changed test output")
