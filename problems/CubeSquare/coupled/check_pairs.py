"""Independent checker using two marked C4s and a partial matching.

No table-generating code or other local module is imported. The program
uses opposite cyclic orderings of the two end faces and obtains all
price lookups by expanding one representative per dihedral orbit.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from functools import cache
from itertools import product
from pathlib import Path
from collections import Counter
import json

HERE=Path(__file__).resolve().parent
T=json.loads((HERE/"weights.json").read_text(encoding="utf-8"))
N=T["scale"]**2
def require(ok,msg):
    if not ok:raise ArithmeticError(msg)
require([Q(T[k],N) for k in ("g","alpha","beta")]==[Q(5093,1250),Q(817,1000),Q(401,1000)],"constants")
prices={}
for key,value in T["price"].items():
    bits=int(key[4],16)
    c=tuple(map(int,key[:4]))
    e=tuple((bits>>j)&1 for j in range(4))
    for i in range(4):
        for u in (1,-1):
            v=[(i+u*j)%4 for j in range(4)]
            lab=tuple(c[x] for x in v)
            edg=tuple(e[x] if u==1 else e[x-1] for x in v)
            require(prices.setdefault((lab,edg),value)==value,"inconsistent face values")
require(len(prices)==417,"incorrect orbit expansion")
# The two cycles use the same order of their four vertical edges.
J=[(4*i+j,4*i+(j+1)%4) for i in range(2) for j in range(4)]+[(j,4+j) for j in range(4)]
def lookup(x,y):
    return next(i for i,(a,b) in enumerate(J) if {a,b}=={x,y})
faces=[(0,1,2,3),(7,6,5,4)]+[(i,(i+1)%4,(i+1)%4+4,i+4) for i in range(4)]
sides=[tuple(lookup(x,c[(i+1)%4]) for i,x in enumerate(c)) for c in faces]
adj=[[i for i,L in enumerate(sides) if k in L] for k in range(12)]
def lifts():
    for s,f in enumerate(faces):
        bridges=[next(k for k,p in enumerate(J) if x in p and k not in sides[s]) for x in f]
        other=[sum(J[k])-x for x,k in zip(f,bridges)]
        around=[sum(adj[k])-s for k in sides[s]]
        yield f,sides[s],bridges,other,around
planes=list(lifts())
def wings():
    for i,(x,y) in enumerate(J):
        result=[]
        for s in adj[i]:
            a=next(j for j in sides[s] if j!=i and x in J[j])
            b=next(j for j in sides[s] if j!=i and y in J[j])
            o=next(j for j in sides[s] if j not in (i,a,b))
            result.append((a,b,o,sum(J[a])-x,sum(J[b])-y,s))
        yield (x,y,*result)
layout=list(wings())
def forms(raw):
    out=[]
    for k in product(range(3),repeat=4):
        for e in product(range(2),repeat=4):
            if sum(e)==4:continue
            h=[(i,(i+1)%4) for i in range(4) if e[i]]
            if raw:
                if any(k[x]!=0 and k[y]!=0 for x,y in h):continue
            elif any(k[x]*k[y]==0 for x,y in h):continue
            out.append((k,e,0))
            if raw and len(h)==3:
                i=e.index(0)
                if k[i]*k[(i+1)%4]!=0 and k[i-1]==k[(i+2)%4]==0:
                    out.append((k,e,1))
    return out
@cache
def val(raw,x,y,r,a,b):
    def read(left,right,w):
        u,v,o,p,q,s=w
        if raw:
            require(left==0,"high first")
            if not r and not (u or v or o):return None
            if right==0:k="HH" if r else "hh"
            elif not r:k="hL"
            elif right==2:k="HB"
            else:k="HR"
            z=(u,v,o,1-int(bool(p)),1-int(bool(q)),s,int(p==1 and u==1),int(q==1 and v==1))
            sub=T["base"]
        else:
            k="0rb"[left]+"0rb"[right]
            if r:k=k.upper()
            z=(u,v,o,p,q)
            sub=T["layers"]
        return sub[k]["".join(str(i) for i in z)]
    def dot(x,y,a,b):
        u=read(x,y,a);v=read(x,y,b)
        if u is None or v is None:return 0
        require(len(u)==len(v),"vector dimension")
        return sum(i*j for i,j in zip(u,v))
    def rev(a):
        u,v,o,j,k,s=a
        return (v,u,o,k,j,s)
    if (raw and x*y!=0) or (not raw and x+y==0):return 0
    if x==y:return dot(x,y,a,b)+dot(y,x,rev(a),rev(b))
    if (x>y if raw else (not x or (y and y<x))):return 2*dot(y,x,rev(a),rev(b))
    return 2*dot(x,y,a,b)
def calc(raw,c,e,m):
    if raw:score=2*N*sum(e)
    else:
        score=0
        for i,x in enumerate(c):
            if not x:continue
            multiplier=T["alpha"] if x==1 else -T["beta"]
            d=sum(e[j] for j,p in enumerate(J) if i in p)
            score+=multiplier*(3-(1+x)*d)-T["g"]*d
    for cycle,es,up,others,around in planes:
        if raw:
            status=tuple(c[y] if not c[x] and e[j] else 0 for x,y,j in zip(cycle,others,up))
            bits=tuple(int(bool(m[v] and not c[x] and not c[cycle[(k+1)%4]]))
                       for k,(x,v) in enumerate(zip(cycle,around)))
            score+=4*prices[status,bits]
        else:score-=2*prices[tuple(c[x] for x in cycle),tuple(e[j] for j in es)]
    for j,(x,y,a,b) in enumerate(layout):
        u,v,o,t,w,s=a;p,q,r,z,h,l=b
        score-=val(raw,c[x],c[y],e[j],(e[u],e[v],e[o],c[t],c[w],m[s]),(e[p],e[q],e[r],c[z],c[h],m[l]))
    return score

def record(raw):
    F=forms(raw)
    require(len(F)==(543 if raw else 417),"face generation")
    cnt=Counter();best=None;rate=None;witness=None
    for x,u,z in F:
        for y,v,w in F:
            links=[(0,1) if (not x[i] or not y[i] if raw else x[i] and y[i]) else (0,) for i in range(4)]
            c=x+y
            for l in product(*links):
                if any(u[i] and v[i] and l[i] and l[(i+1)%4] for i in range(4)):continue
                e=u+v+l
                options=[]
                for j in range(4):
                    k=(j+1)%4
                    # Four cyclic vertices and four edges of this side square.
                    a=(x[j],x[k],y[k],y[j]);b=(u[j],l[k],v[j],l[j])
                    if raw and sum(b)==3:
                        i=b.index(0)
                        if a[i] and a[(i+1)%4] and a[i-1]==a[(i+2)%4]==0:
                            options.append((0,1));continue
                    options.append((0,))
                for marks in product(*options):
                    m=(z,w)+marks
                    value=calc(raw,c,e,m)
                    require(value>=0,("negative score",c,e,m))
                    edges=sum(e);cnt[edges]+=1
                    if (edges if raw else sum(c)) and (best is None or value<best):
                        best=value;witness=(c,e,m)
                    if not raw and edges and (rate is None or value*rate[1]<edges*rate[0]):
                        rate=value,edges
    require((sum(cnt.values()),best)==((2595622,116359681) if raw else (1375665,80363868)),"counts or minimum")
    lines=[f"PASS. {'Raw' if raw else 'Projected'} cube, {len(F)} end faces, {sum(cnt.values())} labelled configurations.",
           f"By edge count {dict(sorted(cnt.items()))}.",f"Minimum nontrivial numerator {best} at {witness}."]
    if rate:
        extra=Q(rate[0],2*N*rate[1])
        require(extra==Q(115854421,3000000000000),"extra margin")
        lines.append(f"Additional score per projected edge at least {extra}.")
    return lines
def main():
    p=ArgumentParser(description=__doc__);p.add_argument("--record",action="store_true");args=p.parse_args()
    result=[]
    for kind in [False,True]:
        report=record(kind);print(*report,sep="\n",flush=True);result+=report
    f=HERE/"pairs.txt";msg="\n".join(result)+"\n"
    if args.record:f.write_text(msg,encoding="utf8")
    elif f.is_file():require(f.read_text(encoding="utf8")==msg,"second log")
if __name__=="__main__":main()
