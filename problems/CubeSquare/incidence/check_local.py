"""Independent integer verifier for the coloured 3-face inequality.

The input is eight lists of explicit integer vectors. No solver, linear
algebra library, symmetry reduction, or generated list of cubes is used.
"""
from __future__ import annotations
import argparse
from collections import Counter
from hashlib import sha256
from itertools import combinations,product
from pathlib import Path
import json

HERE=Path(__file__).resolve().parent
FILE=HERE/"vectors.json"
names=("RR","RB","BB","rr","rb","bb","r0","b0")
def require(ok,*args):
    if not ok:raise ValueError(args)

def read():
    obj=json.loads(FILE.read_bytes())
    require(obj["names"]==list(names),"ordering")
    s=obj["scale"]
    require(type(s)==int and s>0 and s*s%1800==0,"scale")
    vectors=obj["vectors"]
    require(len(vectors)==8,"table count")
    for n,T in enumerate(vectors):
        expected=set()
        for u,v,o in product(range(2),repeat=3):
            for y,z in product(range(3),repeat=2):
                if (u and not y) or (v and not z) or (o and not (y and z)):continue
                if n>=6 and v:continue
                if n<3 and u and v and o:continue
                expected.add(f"{u}{v}{o}{y}{z}")
        require(set(T)==expected,n,"signature list")
        require(len({len(t) for t in T.values()})==1,n,"unequal lengths")
        for k,t in T.items():
            require(all(type(w)==int for w in t),n,k,"nonintegral")
            require(sum(w*w for w in t)<=6*s*s,n,k,"norm")
    return s*s,vectors

def audit():
    L,vec=read()
    # The oriented score includes half the potential at each endpoint.
    # 0 = inactive, 1 = red, 2 = blue. Capital letters indicate a present edge.
    W=(0,163,62)
    U=(0,37,176)
    gram=[]
    for k,T in enumerate(vec):
        gram.append({(u,v):sum(a*b for a,b in zip(T[u],T[v])) for u,v in product(T,repeat=2)})
    def raw(x,y,e,j,k):
        if not (x or y):return 0
        if y and (not x or x>y):
            x,y=y,x
            def rev(t):return t[1]+t[0]+t[2]+t[4]+t[3]
            j,k=rev(j),rev(k)
        g=(x+y-2 if e else 3+x+y-2) if y else 5+x
        potential=U if e else W
        out=(potential[x]+potential[y])*(L//200)-gram[g][j,k]
        if e:
            a=int(j[3:]=="00");b=int(k[3:]=="00")
            out+=(19*(L//6)-28*(L//9)*(a+b)+32*(L//9)*a*b-81*(L//20))
        return out
    # Cache only the fixed two-face data at one root.
    def sig(v):return int(v[0])+2*int(v[1])+4*int(v[2])+8*int(v[3])+24*int(v[4])
    def rev(t):return t[1]+t[0]+t[2]+t[4]+t[3]
    tab=[None]*18
    for x,y,e in product(range(3),range(3),range(2)):
        if e and not (x and y):continue
        allowed=[]
        for a,b,c in product(range(2),repeat=3):
            for Y,Z in product(range(3),repeat=2):
                if (a and not (x and Y)) or (b and not (y and Z)) or (c and not (Y and Z)):continue
                if e and a and b and c:continue
                allowed.append(f"{a}{b}{c}{Y}{Z}")
        q=[None]*(72**2)
        for j,k in product(allowed,repeat=2):
            v=raw(x,y,e,j,k)+raw(y,x,e,rev(j),rev(k))
            q[72*sig(j)+sig(k)]=v
        tab[6*x+2*y+e]=q
    # Enumerate all labelled, square-free graphs, then every admissible
    # assignment of vertex states, including isolated active vertices.
    edges=[(x,y) for x,y in combinations(range(8),2) if x^y in (1,2,4)]
    faces=[sum(1<<i for i,e in enumerate(edges) if all(x&b==a for x in e))
           for b in (1,2,4) for a in (0,b)]
    require(len(edges)==12 and all(f.bit_count()==4 for f in faces),"cube")
    def eid(x,y):return edges.index((min(x,y),max(x,y)))
    data=[]
    for x,y in edges:
        row=[]
        for j in (1,2,4):
            if j!=x^y:row.append((x^j,y^j,eid(x,x^j),eid(y,y^j),eid(x^j,y^j)))
        data.append((x,y,*row))
    histogram=Counter()
    seen=0;nonempty=0;minimum=None;witness=None;edge_min=None
    for mask in range(4096):
        if any(mask&f==f for f in faces):continue
        nonempty+=1
        bits=[mask>>i&1 for i in range(12)]
        choices=[range(3) for _ in range(8)]
        reads=[]
        for i,(x,y,(a,b,c,d,e),(f,g,h,l,m)) in enumerate(data):
            if bits[i]:choices[x]=choices[y]=(1,2)
            val=72*(bits[c]+2*bits[d]+4*bits[e])+bits[h]+2*bits[l]+4*bits[m]
            reads.append((x,y,bits[i],val,a,b,f,g))
        for t in product(*choices):
            z=0
            for x,y,on,o,a,b,f,g in reads:
                z+=tab[6*t[x]+2*t[y]+on][o+576*t[a]+1728*t[b]+8*t[f]+24*t[g]]
            require(z>=0,mask,t,z)
            seen+=1
            histogram[sum(bits)]+=1
            if any(t) and (minimum is None or z<minimum):minimum=z;witness=(mask,t)
            if mask and (edge_min is None or z<edge_min):edge_min=z
    require(nonempty==2902 and seen>0 and minimum>0 and edge_min>0,"enumeration totals")
    return [f"Table file SHA-256 {sha256(FILE.read_bytes()).hexdigest()}.",
        "PASS. Checked all eight index sets, integrality and all squared norm bounds.",
        f"PASS. All {nonempty} square-free labelled edge sets among 4096 masks, and all {seen} legal vertex assignments.",
        f"Assignments by edge count {dict(sorted(histogram.items()))}.",
        f"PASS. All scores nonnegative in units of 1/{2*L}. Minimum with an active vertex {minimum}, for {witness}.",
        f"Minimum with at least one present edge {edge_min}.",
        "Every vertex state is independent unless an edge forces activity. No reduction by cube automorphisms."]

def main():
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument("--record",action="store_true")
    args=parser.parse_args()
    r="\n".join(audit())+"\n"
    print(r,end="")
    log=HERE/"local.txt"
    if args.record:log.write_text(r,encoding="utf-8")
    elif log.is_file():require(r==log.read_text(encoding="utf-8"),"changed record")
if __name__=='__main__':main()
