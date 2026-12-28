"""Second verification using two four-cycles and a partial matching.

This file uses no local modules or symmetry classes. The signs and
coefficients below are derived from the rational potential directly.
"""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from functools import lru_cache
from argparse import ArgumentParser
from collections import Counter
import json

BASE=Path(__file__).resolve().parent
reader=json.loads((BASE/"vectors.json").read_text(encoding="utf8"))
D=reader["scale"]
T=dict(zip(reader["names"],reader["vectors"]))
def need(o,msg):
    if not o:raise ArithmeticError(msg)

@lru_cache(maxsize=None)
def value(x,y,e,j,k):
    if x==y==0:return 0
    a=(F(0),F(63,100),-F(38,100))
    def term(c):
        if not c:return F(0)
        return 1+a[c]*(1-(1+c)*e)
    v=(term(x)+term(y))/2
    if e:
        s=F(3,8)
        p=F(int(j[3]==j[4]==0))
        q=F(int(k[3]==k[4]==0))
        v+=1/s-(p+q)/(4*s*s)+(p-s)*(q-s)/(2*s*s)-F(81,20)
    def rev(p):
        u,w,o,r,t=p
        return (w,u,o,t,r)
    def pair(x,y,j,k):
        if x==0 or (x==2 and y==1):x,y,j,k=y,x,rev(j),rev(k)
        n="0rb"[x]+"0rb"[y]
        g=T[n.upper() if e else n]
        u=g[''.join(map(str,j))];w=g[''.join(map(str,k))]
        need(len(u)==len(w),"dimension")
        return sum(z*r for z,r in zip(u,w))
    amt=2*D**2*v-pair(x,y,j,k)-pair(y,x,rev(j),rev(k))
    need(amt.denominator==1,"scale")
    return amt.numerator

def layers():
    for r in product(range(3),repeat=4):
        for t in product(*[range(2) if r[i] and r[(i+1)%4] else (0,) for i in range(4)]):
            if all(t):continue
            sides=[(t[i-1],t[(i+1)%4],t[(i+2)%4],r[i-1],r[(i+2)%4]) for i in range(4)]
            yield r,t,sides

def run():
    sq=list(layers())
    cnt=Counter();example=None;best=None;ratio=None
    for x,e,l in sq:
        for y,f,r in sq:
            flg=[int(a and b) for a,b in zip(e,f)]
            for t in product(*[range(2) if x[i] and y[i] else (0,) for i in range(4)]):
                if any(flg[i] and t[i] and t[(i+1)%4] for i in range(4)):continue
                z=0
                for i in range(4):
                    j=(i+1)%4
                    z+=value(x[i],x[j],e[i],l[i],(t[i],t[j],f[i],y[i],y[j]))
                    z+=value(y[i],y[j],f[i],r[i],(t[i],t[j],e[i],x[i],x[j]))
                    z+=value(x[i],y[i],t[i],(e[i-1],f[i-1],t[i-1],x[i-1],y[i-1]),
                                            (e[i],f[i],t[j],x[j],y[j]))
                size=sum(e)+sum(f)+sum(t)
                cnt[size]+=1
                if z<0:raise ArithmeticError((x,y,e,f,t,z))
                if (any(x) or any(y)) and (best is None or best>z):
                    best=z;example=(x,y,e,f,t)
                if size and (ratio is None or z*ratio.denominator<size*ratio.numerator):
                    ratio=F(z,size)
    need(sum(cnt.values())==1375665 and best>0,"number or sign")
    lines=[f"PASS. {len(sq)} legal labelled four-cycles. {sum(cnt.values())} pairs with admissible matching.",
           f"Cases by total edge count {dict(sorted(cnt.items()))}.",
           f"Minimum nonempty score numerator {best} over {2*D**2}. Witness {example}.",
           f"PASS. The least score per present edge is exactly {ratio/(2*D*D)}.",
           "Computed from rational endpoint contributions, both orientations, and raw vector products."]
    return "\n".join(lines)+"\n"
if __name__=="__main__":
    a=ArgumentParser(description=__doc__);a.add_argument("--record",action="store_true");opt=a.parse_args()
    text=run();print(text,end="")
    p=BASE/"pairs.txt"
    if opt.record:p.write_text(text,encoding="utf8")
    elif p.exists():need(p.read_text(encoding="utf8")==text,"log differs")
