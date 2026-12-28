"""Test the three-block construction and the separate lower-bound charging argument."""
from __future__ import annotations
import argparse
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
from random import Random
from check import check, edges, closes

ROOT=Path(__file__).resolve().parents[1]

def require(condition, *context):
    if not condition:
        raise ArithmeticError(context)

def perfect(m):
    require((m & (m+1))==0 and m>0,m)
    def syndrome(x):
        value=0
        for i in range(m):
            if (x>>i)&1:
                value ^= i+1
        return value
    return {x for x in range(1<<m) if not syndrome(x)}

def domination(m, seed):
    if seed is None:
        return perfect(m)
    # A deliberately nonperfect set, possibly containing adjacent words.
    rng=Random(seed)
    words=list(range(1<<m))
    rng.shuffle(words)
    covered=set()
    chosen=set()
    for x in words:
        if x not in covered or rng.randrange(7)==0:
            chosen.add(x)
            covered.add(x)
            covered.update(x^(1<<j) for j in range(m))
    return chosen

def make(d,widths,seed):
    require(len(widths)==3 and sum(widths)<=d and min(widths)>0)
    origin,owner,masks,dests=[],[],[],[]
    for i,m in enumerate(widths):
        C=domination(m,None if seed is None else seed+17*i)
        start=len(owner)
        origin.append(start)
        owner.extend([i]*m)
        masks.append((1<<m)-1)
        dest={x: min((j+start for j in range(m) if x^(1<<j) in C),default=None)
              for x in range(1<<m) if x not in C}
        require(None not in dest.values())
        dests.append(dest)
    owner.extend([-1]*(d-len(owner)))
    def at(x,b):
        return dests[b].get((x>>origin[b])&masks[b])
    labels=[tuple(b for b in range(3) if at(x,b) is None) for x in range(1<<d)]
    def tau(j,b):
        return b==((owner[j]+1)%3)
    kept=set()
    for x in range(1<<d):
        if not labels[x]:
            for b in range(3):
                j=at(x,b)
                kept.add((x&~(1<<j),j))
    spokes=len(kept)
    for x,j in edges(d):
        y=x^(1<<j)
        if len(labels[x])==1 and labels[x]==labels[y]:
            i=labels[x][0]
            if i!=owner[j] and (x.bit_count()%2)==tau(j,i):
                kept.add((x,j))
    seed_size=len(kept)
    rest=[]
    for x,j in edges(d):
        y=x^(1<<j)
        if not labels[x] and not labels[y]:
            require((x,j) not in kept and closes(kept,x,j,d),d,x,j)
        if (x,j) in kept:
            require(not closes(kept,x,j,d),"seed square",d,x,j)
        else:
            rest.append((x,j))
    if seed is not None:
        Random(seed).shuffle(rest)
    for x,j in rest:
        if not closes(kept,x,j,d):
            kept.add((x,j))
    require(check(d,kept)==(True,len(kept)),"face audit",d,widths)
    cats=Counter()
    t=Counter()
    b=Counter()
    for x,j in edges(d):
        y=x^(1<<j)
        for u,v in ((x,y),(y,x)):
            if len(labels[u])==1 and labels[u][0]!=owner[j] and len(labels[v])>=2:
                b[u]+=1
        if (x,j) not in kept:
            continue
        if max(len(labels[x]),len(labels[y]))>=2:
            cats["multi"]+=1
        elif owner[j] in labels[x] or owner[j] in labels[y]:
            cats["spoke"]+=1
        else:
            require(len(labels[x])==1 and labels[x]==labels[y],"unclassified",x,j)
            if tau(j,labels[x][0])==(x.bit_count()%2):
                cats["parity"]+=1
            else:
                cats["extra"]+=1
                t[x]+=1
                t[y]+=1
    for x,j in kept:
        y=x^(1<<j)
        if len(labels[x])==1 and labels[x]==labels[y] and owner[j]!=labels[x][0] and tau(j,labels[x][0])!=(x.bit_count()%2):
            require(t[x]<=1+b[y] and t[y]<=1+b[x],"opposite corner",x,y)
    N=1<<d
    rho=[1-F(len(out),1<<m) for m,out in zip(widths,dests)]
    bounds=[sum(r*m for r,m in zip(rho,widths)),d*sum(x*y for x,y in combinations(rho,2)),
            sum((d-m)*r/4 for r,m in zip(rho,widths)),
            sum(r*(1+(d-m)*(sum(rho)-r))/2 for r,m in zip(rho,widths))]
    for name,bound in zip(("spoke","multi","parity","extra"),bounds):
        require(cats[name]<=N*bound,d,name,cats,bounds)
    require(len(kept)==sum(cats.values()))
    if seed is None:
        require(max(t.values(),default=0)<=3,"extra degree")
    return kept,(spokes,seed_size,cats["extra"],max(t.values(),default=0))

def charge(d,kept,cut):
    N=1<<d
    adj=[set() for _ in range(N)]
    for x,i in kept:
        y=x^(1<<i)
        adj[x].add(y)
        adj[y].add(x)
    H={x for x in range(N) if len(adj[x])>cut}
    p={h:len(adj[h]-H) for h in H}
    q={h:len(adj[h]&H) for h in H}
    P,Q=sum(p.values()),sum(q.values())
    t=Counter()
    W=Counter()
    for x,i in edges(d):
        y=x^(1<<i)
        if (x,i) in kept or x in H or y in H:
            continue
        for h in sorted(adj[x]&H):
            k=h^(1<<i)
            if k in H and k in adj[h] and k in adj[y]:
                t[x,h]+=1
                t[y,k]+=1
                W[h]+=1
                W[k]+=1
                break
    S=sum(W.values())
    A=sum(v*v for v in t.values())
    B=sum(p[h]*W[h] for h in H)
    C=sum(q[h]*W[h] for h in H)
    require(S==sum(t.values()) and P*2+Q<=2*len(kept))
    require((d*N-S)*cut<=(2*cut+4*cut**2+4*d)*len(kept))
    require(A<=C and A+2*B+2*C<=(2*d+1)*S,d,cut,A,B,C,S)
    require(6*A+P*d*d+6*d*(d*N-S)>=5*d*d*N)
    require(4*B<=(P-N)*d*d+2*d*(d*N-S)+2*S and S*S<=B*Q)
    return S

def run():
    lines=[]
    def say(s):
        lines.append(s)
        print(s,flush=True)
    cases=[(d,w,None) for w in [(1,1,1),(1,1,3),(3,1,3),(3,3,3),(7,3,3)]
           for d in range(sum(w),min(13,sum(w)+2)+1)]
    cases += [(d,w,413+j) for j,(d,w) in enumerate([
        (6,(2,2,2)),(7,(2,1,4)),(8,(2,2,3)),(9,(3,3,2)),(10,(2,4,4)),
        (11,(3,4,3)),(12,(2,5,3)),(12,(5,2,5)),(13,(4,3,4))])]
    trials=total=0
    for d,w,r in cases:
        kept,(spokes,pre,extra,maxdeg)=make(d,w,r)
        for b in range(1,d+1):
            total+=charge(d,kept,b)
            trials+=1
        say(f"d={d:2}  blocks={w}  {'perfect' if r is None else 'general'}  "
            f"spokes={spokes:5}  initial={pre:5}  final={len(kept):5}  extra={extra:4}  extra_max={maxdeg}")
    say(f"PASS. {len(cases)} saturated examples checked by face enumeration. {trials} degree cutoffs, {total} oriented witnesses.")
    for d in range(765,100001):
        R=1<<(((d+3)//3).bit_length()-1)
        u=(d+3)//R-3
        require(0<=u<=2 and R>=256)
        # Multiply the four estimates for perfect codes by 8 R^2.
        num=24*R*R+24*d+((d+1)*(6-u)-6*R)*R+36*R
        require(num<=44*R*R,d,R,u)
    say("PASS. The explicit upper estimate is at most 11/2 for every d from 765 to 100000.")
    say("Tests are supplementary. No minimum or convergence claim follows from finite enumeration.")
    return "\n".join(lines)+"\n"

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record",action="store_true")
    args=parser.parse_args()
    note=run()
    log=ROOT/"verification/blocks.txt"
    if args.record:
        log.write_text(note,encoding="utf-8")
    elif log.is_file():
        require(note==log.read_text(encoding="utf-8"),"test output changed")
