"""End-to-end tests of the projected layers on small saturated cubes. Standard library only."""
from argparse import ArgumentParser
from collections import Counter,defaultdict
from itertools import product
from pathlib import Path
from blocks import edges,make,require
from sharp_certificate import BITS,H,ROOTS,missing

ROOT=Path(__file__).resolve().parents[1]
L=1530**2

def B(d,t):
    return 10924200*d*d*t-10143900*d*t*t-4681800*t**3

def J(d,w):
    return 8843400*d*d-22195200*d*w+18496000*w*w-max(4590*w-2040*d,0)**2

def audit(d,graph,b):
    N=1<<d
    V=range(N)
    bits=[1<<j for j in range(d)]
    adj=[set() for _ in V]
    for x,i in graph:
        y=x^(1<<i)
        adj[x].add(y);adj[y].add(x)
    high={h for h in V if len(adj[h])>b}
    p={h:len(adj[h]-high) for h in high}
    q={h:len(adj[h]&high) for h in high}
    P,Q=sum(p.values()),sum(q.values())
    R=sum(len(adj[x]-high) for x in V if x not in high)
    require(2*P+Q+R==2*len(graph),"cut")
    layer={a:set() for a in bits}
    mark=defaultdict(set)
    served=Counter()
    for x,i0 in edges(d):
        i=1<<i0;y=x^i
        if (x,i0) in graph or x in high or y in high:continue
        for a in bits:
            h=x^a;g=y^a
            if h in high and g in high and h in adj[x] and g in adj[y] and g in adj[h]:
                for v,z in ((x,h),(y,g)):
                    layer[a].add((z,i));mark[z,i].add(a);served[v]+=1
                break
    S=sum(served.values());delta=d*N-S
    require(S==sum(map(len,layer.values()))==sum(map(len,mark.values())),"projection")
    require(delta<=(2*b+1)*R+2*d*len(high),"discarded")
    full=distinct=upper=side=0
    starts=Counter();present=0
    for a,F in layer.items():
        if not F:continue
        t=Counter(h for h,i in F)
        for h,f in t.items():
            require(h in high and f<=q[h] and h^a not in high and h^a in adj[h],"degree")
            starts[h^a]+=f
            side+=B(d,f)
            bonus=39015*d*d*max(3*d-10*q[h],0)
            require(B(d,f)+bonus<=min(3706425*d**3-2731050*d*d*f,1473900*d**3+2601000*d*d*f),"tangent")
        for h,i in product(V,bits):
            g=h^i
            def triple(j):return (int((h,j) in F),int((g,j) in F),int((h^j,i) in F))
            if (h,i) in F:
                present+=1
                require((g,i) in F and mark[h,i]==mark[g,i],"orientation")
                w=len(mark[h,i]);u=t[h];v=t[g]
                require(w<=p[h],"mark budget")
                f=[]
                for j in bits:
                    if j in mark[h,i]:
                        require(t[h^j]==t[g^j]==0 and triple(j)==(0,0,0),"isolation")
                        f.append(7)
                    else:
                        f.append(0 if j==i else BITS.index(triple(j)))
                mat=[[H[x][y] for y in f] for x in f]
                added=sum(sum(row[x] for x in f)**2 for row in ROOTS)
                bound=10357182*d*d-5071950*d*(u+v)-L*(u*u+v*v)-22195200*d*w+18496000*w*w
                require(sum(map(sum,mat))+added==bound,"square identity")
                correction=max(4590*w-2040*d,0)**2
                require(added>=correction,"last square")
                upper+=bound-correction
            else:
                z=[missing(triple(j)) for j in bits]
                if not any(u or v for u,v in z):continue
                mat=[[-154031*(u*s+v*r) for s,r in z] for u,v in z]
                require(sum(map(sum,mat))<=0,"absent score")
            full+=sum(map(sum,mat))
            distinct+=sum(mat[j][k] for j in range(d) for k in range(d) if j!=k and bits[j]!=i and bits[k]!=i)
    require(starts==served and present==S,"tally")
    require(distinct>=0 and -10*L*d*S<=full<=upper,"score",d,b,S,distinct,full,upper)
    core=0
    for h in high:
        for g in adj[h]&high:
            w=len(mark.get((h,h^g),()))
            amount=w*J(d,w);core+=amount
            require(amount+39015*d*d*max(3*d-9*p[h],0)<=1170450*d**3,"width bound")
    require(upper==side+core-9410418*d*d*S,"collected score")
    require((9410418*d*d-10*L*d)*S<=side+core,"global inequality")
    return S,full,distinct

def main():
    ap=ArgumentParser(description=__doc__)
    ap.add_argument("--record",action="store_true")
    args=ap.parse_args()
    rows=[];tests=witnesses=nonzero=0
    for d,widths,seed in [(6,(2,2,2),413),(7,(3,1,3),None),(8,(3,3,2),415),(9,(3,3,3),None)]:
        G,_=make(d,widths,seed)
        total=0
        for b in range(d+1):
            s,f,c=audit(d,G,b)
            tests+=1;total+=s;nonzero+=bool(s)
        witnesses+=total
        rows.append(f"d={d}  edges={len(G)}  cutoffs=0..{d}  served orientations across cutoffs={total}")
    require(witnesses>100 and nonzero>=4,"nonempty cases")
    rows.extend([f"PASS. {tests} cutoffs, {nonzero} with nonempty layers. Checked {witnesses} served orientations.",
        "PASS. Counts, isolation, all ordered scores with repeated coordinates, four squares, tangents and projection agree.",
        "These small graphs test the score calculation. The d >= 4000 and d >= 5000 statements are proved in Lean."])
    report="\n".join(rows)+"\n"
    print(report,end="")
    out=ROOT/"verification/sharp-examples.txt"
    if args.record:out.write_text(report,encoding="utf-8")
    elif out.is_file():require(out.read_text(encoding="utf-8")==report,"log differs")

if __name__=="__main__":main()
