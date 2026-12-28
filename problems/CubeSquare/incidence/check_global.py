"""Projection and aggregation checks independent of the two local enumeration programs."""
from __future__ import annotations
from argparse import ArgumentParser
from collections import Counter,defaultdict
from pathlib import Path
from fractions import Fraction as F
import json,sys
from random import Random
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"tools"))
from blocks import make,require,edges
from check import closes,check

record=json.loads((HERE/"vectors.json").read_text(encoding="utf8"))
scale=record["scale"]
L=scale**2
g=20253349*(L//5000000)
T=dict(zip(record["names"],record["vectors"]))
weight=[[0,163,62],[0,37,176]]
def root(c,on,x,y,v,current):
    if not c[x] or (c[x]==2 and c[y]==1):x,y=y,x
    name='0rb'[c[x]]+'0rb'[c[y]]
    vectors=T[name.upper() if on else name]
    out=[]
    for a in v:
        if x^a==y:out.append([0]*len(next(iter(vectors.values()))));continue
        f=f"{int(x^a in current[x])}{int(y^a in current[y])}{int(y^a in current[x^a])}{c[x^a]}{c[y^a]}"
        out.append(vectors[f])
    return out

def audit(d,G,b):
    N=1<<d
    bits=[1<<i for i in range(d)]
    V=range(N);adj=[set() for x in V]
    for x,i in G:
        y=x^(1<<i);adj[x].add(y);adj[y].add(x)
    H={x for x in V if len(adj[x])>b}
    palette=[{x^h for h in adj[x]&H} if x not in H else set() for x in V]
    P=sum(map(len,palette));Q=sum(len(adj[x]&H) for x in H)
    R=sum(len(adj[x]-H) for x in V if x not in H)
    require(2*P+Q+R==2*len(G) and (b+1)*len(H)<=P+Q,'cut')
    layers={a:[set() for _ in V] for a in bits}
    support=defaultdict(set)
    for x,ii in edges(d):
        y=x^(1<<ii)
        if y in adj[x]:continue
        for a in sorted(palette[x]&palette[y]):
            if y^a in adj[x^a]:
                layers[a][x].add(y);layers[a][y].add(x)
                support[x^a,y^a].add(a);support[y^a,x^a].add(a)
                break
    S=sum(map(len,support.values()));delta=d*N-S
    require(delta<=(2*b+1)*R+2*d*len(H),'loss')
    C=apart=contrib=0
    C0=neg=0
    reds=blues=0
    for a in bits:
        current=layers[a]
        c=[(1 if len(palette[x])<=2 else 2) if a in palette[x] else 0 for x in V]
        reds+=sum(k==1 for k in c)
        blues+=sum(k==2 for k in c)
        for x in V:
            for i in bits:
                y=x^i
                if not (c[x] or c[y]):continue
                on=int(y in current[x]);require(not on or (c[x] and c[y]),'activity')
                m=[int(not c[x^j] and not c[y^j]) for j in bits]
                base=(weight[on][c[x]]+weight[on][c[y]])*(L//200)
                if on:
                    w=len(support[x^a,y^a]);W=sum(m)
                    require(1<=w<=W<=d and all(m[j.bit_length()-1] for j in support[x^a,y^a]),"width")
                    num=19*L//6*d*d-56*L//9*d*W+32*L//9*W*W
                    require(2*w*num<=L*d**3,'core')
                    contrib+=num
                apart+=base*d*d
                vec=root(c,on,x,y,bits,current)
                gram=sum(sum(r)**2 for r in zip(*vec))
                neg+=gram
                row=d*d*(base-on*g)+(num if on else 0)-gram
                repeated=0
                for j,u in enumerate(bits):
                    for k,v in enumerate(bits):
                        if i!=u and i!=v and u!=v:continue
                        sc=base+on*(19*(L//6)-(28*(L//9))*(m[j]+m[k])+32*(L//9)*m[j]*m[k]-g)
                        repeated+=sc-sum(l*r for l,r in zip(vec[j],vec[k]))
                C+=row;C0+=row-repeated
    require(reds+blues==P,'mass')
    require(C0>=0 and C>=-60*L*d*d*P,'total',d,b)
    require(2*contrib<=L*d**3*Q,'grouped widths')
    require(100*apart<=L*d*d*(100*d*P+126*delta),'term')
    require(C==apart+contrib-g*d*d*S-neg,'algebra')
    require(g*d*N<=L*d*len(G)-(L//2)*d*R+(g+1134000000)*delta+60*L*P,'estimate')
    return S,int(reds>0 and blues>0)

def main():
    par=ArgumentParser(description=__doc__);par.add_argument("--record",action="store_true")
    args=par.parse_args()
    tests=count=mixed=0
    cases=[(6,(2,2,2),413),(7,(3,3,1),None),(8,(3,2,3),417)]
    for d,widths,r in cases:
        graphs=[make(d,widths,r)[0]]
        a=list(edges(d));Random(d+9).shuffle(a);G=set()
        for x,i in a:
            if not closes(G,x,i,d):G.add((x,i))
        require(check(d,G)==(True,len(G)),'random graph')
        graphs.append(G)
        for G in graphs:
            for b in range(d+1):
                s,m=audit(d,G,b)
                tests+=1;count+=s;mixed+=m
    A=g+1134000000
    require(2*A*(2*310+22)<=L*310*22 and 2*A*2<L*22,'cutoff')
    require(88*A<=468*L and A*44>=60*L,'finite result')
    for z in (F(1,7),F(3,8),F(1,2),F(1),F(5,4)):
        h=F(19,6)-F(56,9)*z+F(32,9)*z*z
        require(F(1,2)-z*h==(1-z)*(3-8*z)**2/18,'cubic')
    msg=(f"PASS. Six saturated graphs, {tests} degree cutoffs, {mixed} with both colours, {count} served orientations.\n"
         "PASS. Endpoint colouring, availability, width, diagonal charges, aggregate signs and finite estimate.\n"
         "PASS. Polynomial, d >= 310 cutoff, strengthened rate 20253349/5000000 and d+468 denominator checked.\n")
    print(msg,end="")
    p=HERE/"global.txt"
    if args.record:p.write_text(msg,encoding="utf8")
    elif p.exists():require(p.read_text(encoding="utf8")==msg,"global log differs")
if __name__=='__main__':main()
