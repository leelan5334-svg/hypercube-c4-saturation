"""Independent matching enumeration and rational proof of a uniform envelope.

Each line is tested using the two opposite four-cycles of the cube.
This program has no dependency on the other certificate checker.
"""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from functools import lru_cache
from argparse import ArgumentParser
from collections import Counter
import json

BASE=Path(__file__).resolve().parent
reader=json.loads((BASE/"dense.json").read_text(encoding="utf8"))
D=reader["scale"]
V=[dict(zip(reader["names"],q["v"])) for q in reader["lines"]]
W=D**2
Y=(0,W+reader["alpha"],W-reader["beta"])
def need(o,msg):
    if not o:raise ArithmeticError(msg)

@lru_cache(maxsize=None)
def value(x,y,e,j,k):
    if x==y==0:return tuple([0]*len(V))
    def rev(p):
        u,w,o,r,t=p
        return (w,u,o,t,r)
    def pair(T,x,y,j,k):
        if x==0 or (x==2 and y==1):x,y,j,k=y,x,rev(j),rev(k)
        n="0rb"[x]+"0rb"[y]
        g=T[n.upper() if e else n]
        u=g[''.join(map(str,j))];w=g[''.join(map(str,k))]
        need(len(u)==len(w),"dimension")
        return sum(z*r for z,r in zip(u,w))
    return tuple(pair(T,x,y,j,k)+pair(T,y,x,rev(j),rev(k)) for T in V)

def envelope():
    # A piecewise linear proof, using only the consecutive seams of
    # the proposed upper envelope. Each adjacent pair meets at a rational f.
    lines=[(F(q["b"],W),F(q["z"],W)) for q in reader["lines"]]
    a,b,g=(F(reader[k],W) for k in ("alpha","beta","g"))
    need(g>3*b+F(1,2) and min(a,b)>=0 and b<=1,"range")
    need(all(d>r for (q,r),(c,d) in zip(lines,lines[1:])),"slope order")
    breakpoints=[F(0)]+[(q-c)/(d-r) for (q,r),(c,d) in zip(lines,lines[1:])]+[F(1)]
    need(all(x<y for x,y in zip(breakpoints,breakpoints[1:])),"seam order")
    for (h,z),left,right in zip(lines,breakpoints,breakpoints[1:]):
        for f in [left,right]:
            lower=h+z*f
            need(lower>=0,"nonnegative linear bound")
            # Here (sqrt(lower)+sqrt(1/2))^2 >= g+lambda(f).
            gap=g+2*a*f-3*b*(1-f)-lower-F(1,2)
            need(gap<=0 or gap*gap<=2*lower,"separation")
    return [f"PASS. g={g}, alpha={a}, beta={b}. A covering by {len(lines)} closed intervals.",
            "Seams "+", ".join(str(x) for x in breakpoints)+"."]

def layers():
    for r in product(range(3),repeat=4):
        for t in product(*[range(2) if r[i] and r[(i+1)%4] else (0,) for i in range(4)]):
            if all(t):continue
            sides=[(t[i-1],t[(i+1)%4],t[(i+2)%4],r[i-1],r[(i+2)%4]) for i in range(4)]
            yield r,t,sides

def run():
    sq=list(layers())
    cnt=Counter();best=[None]*len(V)
    for x,e,l in sq:
        for y,f,r in sq:
            flg=[int(a and b) for a,b in zip(e,f)]
            for t in product(*[range(2) if x[i] and y[i] else (0,) for i in range(4)]):
                if any(flg[i] and t[i] and t[(i+1)%4] for i in range(4)):continue
                terms=[]
                for i in range(4):
                    j=(i+1)%4
                    terms.append(value(x[i],x[j],e[i],l[i],(t[i],t[j],f[i],y[i],y[j])))
                    terms.append(value(y[i],y[j],f[i],r[i],(t[i],t[j],e[i],x[i],x[j])))
                    terms.append(value(x[i],y[i],t[i],(e[i-1],f[i-1],t[i-1],x[i-1],y[i-1]),
                                            (e[i],f[i],t[j],x[j],y[j])))
                size=sum(e)+sum(f)+sum(t)
                cnt[size]+=1
                points=sum(map(Y.__getitem__,x))+sum(map(Y.__getitem__,y))
                red=sum(e[i]*((x[i]==1)+(x[(i+1)%4]==1))+
                        f[i]*((y[i]==1)+(y[(i+1)%4]==1))+
                        t[i]*((x[i]==1)+(y[i]==1)) for i in range(4))
                for k,items in enumerate(zip(*terms)):
                    q=reader['lines'][k]
                    v=3*points-2*q["b"]*size-q["z"]*red-sum(items)
                    if v<0:raise ArithmeticError((k,x,y,e,f,t,v))
                    if points and (best[k] is None or v<best[k]):best[k]=v
    need(sum(cnt.values())==1375665 and min(best)>0,"number or sign")
    lines=envelope()+[f"PASS. {len(sq)} legal labelled four-cycles and {sum(cnt.values())} pairs with admissible matching.",
           f"Cases by total edge count {dict(sorted(cnt.items()))}.",
           f"Minimum nonempty numerators {best} over {2*W}.",
           "Direct vertex and edge counts, both orientations, scalar integer products. No lane packing."]
    return "\n".join(lines)+"\n"
if __name__=="__main__":
    a=ArgumentParser(description=__doc__);a.add_argument("--record",action="store_true");opt=a.parse_args()
    text=run();print(text,end="")
    p=BASE/"dense-pairs.txt"
    if opt.record:p.write_text(text,encoding="utf8")
    elif p.exists():need(p.read_text(encoding="utf8")==text,"log differs")
