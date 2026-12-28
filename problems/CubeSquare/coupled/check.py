"""Check the two three-cube inequalities on every labelled input.

Only the Python standard library is needed. Each dot product, face
price and cube score is an integer at the indicated scale.
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import product, combinations
from pathlib import Path
import json
BASE=Path(__file__).resolve().parent
PATH=BASE/"weights.json"
def need(test,*why):
    if not test: raise ValueError(why)

def no_duplicates(pairs):
    need(len(dict(pairs))==len(pairs),"duplicate key")
    return dict(pairs)
table=json.loads(PATH.read_bytes(),object_pairs_hook=no_duplicates)
scale=table["scale"]
W=scale**2
g,alpha,beta=[table[k] for k in ["g","alpha","beta"]]
need(scale==10**6 and 1250*g==5093*W and 1000*alpha==817*W and 1000*beta==401*W,"parameters")
need(all(type(k) is int for k in (scale,g,alpha,beta,*table["price"].values())),"integer weights")
A=(0,alpha,-beta)
L=(0,2*alpha,-3*beta)
def sig(c,e):
    # Walk either way from any of the four vertices, reading outgoing
    # edges in the same cyclic order. The least edge mask wins first.
    choices=[]
    for v in range(4):
        for step in (1,-1):
            cs=tuple(c[(v+step*i)%4] for i in range(4))
            m=sum(e[(v+step*i-(step<0))%4]<<i for i in range(4))
            choices.append((m,cs))
    m,t=min(choices)
    return ''.join(map(str,t))+format(m,'x')
def price(c,e):
    return table["price"][sig(c,e)]
D=(1,2,4)
E=[(x,x^j) for x in range(8) for j in D if x<x^j]
def edge(x,y):return E.index((min(x,y),max(x,y)))
C=[]
for a in D:
    b,c=[z for z in D if z!=a]
    for x in (0,a):
        C.append((x,x^b,x^b^c,x^c))
side=[[edge(f[k],f[(k+1)%4]) for k in range(4)] for f in C]
adj=[[next(n for n in range(6) if n!=t and k in side[n]) for k in side[t]] for t in range(6)]
touch=[[(t,p) for t,row in enumerate(side) for p,e in enumerate(row) if e==k] for k in range(12)]
need(all(len(i)==2 for i in touch),"cube")
face_mask=[sum(1<<e for e in l) for l in side]
edge_faces=[[sum(((b>>k)&1)<<j for j,k in enumerate(s)) for s in side] for b in range(4096)]
opposite=[[sum(((s>>k)&1)<<j for j,k in enumerate(z)) for z in adj] for s in range(64)]
def subsets(n):
    m=n
    while True:
        yield m
        if not m:return
        m=(m-1)&n
def pack(t):return ''.join(map(str,t))
def valid(c,e,raw):
    if all(e):return False
    for k,v in enumerate(e):
        if v and bool(c[k] and c[(k+1)%4])==raw:return False
    return True
def canmark(c,e):
    # A marked face is a path with high internal and low end vertices.
    return sum(e)==3 and all((e[i]+e[i-1]==2)==(c[i]==0) for i in range(4))

def flag(c,e,m,raw):
    x,y,b,a=c
    r,v,o,u=e
    if raw:
        if x and y:return None
        if x:return flag((y,x,a,b),(r,u,o,v),m,raw)
        if not (r or v or o or u):return None
        name=("HH" if r else "hh") if y==0 else (("HR" if y==1 else "HB") if r else "hL")
        return name,pack((u,v,o,int(a==0),int(b==0),m,u*int(a==1),v*int(b==1)))
    if x==y==0:return None
    if x==0 or (x==2 and y==1):return flag((y,x,a,b),(r,u,o,v),m,raw)
    k="0rb"[x]+"0rb"[y]
    return (k.upper() if r else k),pack((u,v,o,a,b))

def local_tables(raw):
    vec=table["base" if raw else "layers"]
    cap=5 if raw else 6
    names=({"HH","hh","HB","HR","hL"} if raw else {"RR","RB","BB","rr","rb","bb","r0","b0"})
    need(set(vec)==names,"blocks")
    for k,T in vec.items():
        need(len(set(map(len,T.values())))==1,k,"vector dimension")
        for f,v in T.items():
            need(v and all(type(x) is int for x in v),k,f,"integer vector")
            need(sum(x*x for x in v)<=cap*W,k,f,"squared norm")
    seen=set();pairs={};squares={};keys=set()
    def number(c,e,m):
        left=flag(c,e,m,raw)
        right=flag((c[1],c[0],c[3],c[2]),(e[0],e[3],e[2],e[1]),m,raw)
        for f in (left,right):
            if f is not None:seen.add(f)
        return pairs.setdefault((left,right),len(pairs))
    for c in product(range(3),repeat=4):
        for bits in range(15):
            e=tuple(bits>>k&1 for k in range(4))
            if not valid(c,e,raw):continue
            if not raw:
                fee=sum(A[v] for v in c)-2*price(c,e)-sum(
                    g+(L[c[i]]+L[c[(i+1)%4]])//2 for i,v in enumerate(e) if v)
                keys.add(sig(c,e))
            else:fee=sum(e)*W
            for marked in range(1+int(raw and canmark(c,e))):
                for rev in (0,1):
                    p=[]
                    for i in range(4):
                        v=c[i:]+c[:i];w=e[i:]+e[:i]
                        if ((i>=2)^bool(rev)):
                            v=(v[1],v[0],v[3],v[2]);w=(w[0],w[3],w[2],w[1])
                        p.append(number(v,w,marked))
                    squares[c,bits,marked,rev]=(fee,p)
    need(seen=={(k,f) for k,T in vec.items() for f in T},"unexpected or missing vector",seen.symmetric_difference({(k,f) for k,T in vec.items() for f in T}))
    if not raw:need(keys==set(table["price"]) and table["price"]["00000"]==0,"square prices")
    def dot(x,y):
        if x is None or y is None:return 0
        if x[0]!=y[0]:return None
        row=vec[x[0]]
        return sum(a*b for a,b in zip(row[x[1]],row[y[1]]))
    def score(p,q):
        u=dot(p[0],q[0]);v=dot(p[1],q[1])
        return None if u is None or v is None else u+v
    matrix=[[score(p,q) for q in pairs] for p in pairs]
    return squares,matrix

def run(raw):
    sq,mat=local_tables(raw)
    proj={}
    if raw:
        for c in product(range(3),repeat=4):
            proj[c]=[]
            for w in range(16):
                e=tuple((w>>j&1) if c[j] and c[(j+1)%4] else 0 for j in range(4))
                proj[c].append(4*price(c,e) if not all(e) else None)
    hist=Counter();mn=None;arg=None;ratio=None;sample=None
    graphsets=set()
    for c in product(range(3),repeat=8):
        allow=sum(1<<j for j,(x,y) in enumerate(E) if bool(c[x] and c[y])!=raw)
        colors=[tuple(c[v] for v in f) for f in C]
        lookup=[[(sq.get((t,k,0,0)),sq.get((t,k,1,0))) for k in range(15)] for t in colors]
        for mask in subsets(allow):
            codes=edge_faces[mask]
            if 15 in codes:continue
            graphsets.add(mask)
            pick=[lookup[j][m] for j,m in enumerate(codes)]
            options=sum((p[1] is not None)<<j for j,p in enumerate(pick))
            if raw:
                prices=[]
                for q,cycle in enumerate(C):
                    d=D[q//2]
                    t=tuple(c[x^d] if c[x]==0 and (mask>>edge(x,x^d))&1 else 0 for x in cycle)
                    prices.append(proj[t])
            for marked in subsets(options):
                data=[p[marked>>i&1] for i,p in enumerate(pick)]
                fee=sum(x[0] for x in data)
                if raw:fee+=sum(prices[q][v] for q,v in enumerate(opposite[marked]))
                loss=0
                for (i,j),(h,k) in touch:loss+=mat[data[i][1][j]][data[h][1][k]]
                score=fee-loss
                if score<0:raise ValueError(("negative",raw,c,mask,marked,score))
                hist[mask.bit_count()]+=1
                if (mask if raw else any(c)) and (mn is None or score<mn):
                    mn=score;arg=(c,mask,marked)
                if not raw and mask and (ratio is None or score*ratio[1]<ratio[0]*mask.bit_count()):
                    ratio=(score,mask.bit_count());sample=(c,mask)
    need(mn is not None and mn>0 and len(graphsets)==2902,"strict margin and coverage")
    lines=[("Raw cube" if raw else "Projected cube")+f". Checked {sum(hist.values())} labelled cases over all 2902 square-free edge masks.",
           f"By edge count {dict(sorted(hist.items()))}.",f"Smallest nontrivial score, in units of 1/{2*W}, is {mn} at {arg}."]
    if ratio:
        extra=Fraction(ratio[0],ratio[1]*2*W)
        lines.append(f"Minimum additional score per projected edge {extra}, attained at {sample}.")
    return lines
def main():
    p=ArgumentParser(description=__doc__);p.add_argument("--record",action="store_true")
    args=p.parse_args()
    lines=["Two three-cube inequalities. Integer arithmetic, all labelled graphs and all vertex labels.",
           "Weights SHA-256 "+sha256(PATH.read_bytes()).hexdigest()+".",
           "g = 5093/1250, alpha = 817/1000, beta = 401/1000."]
    for raw in (False,True):lines.extend(run(raw))
    lines.append("PASS. All 13 vector blocks, norms, prices and both local inequalities.")
    record="\n".join(lines)+"\n";print(record,end="")
    f=BASE/"checked.txt"
    if args.record:f.write_text(record,encoding="utf8")
    elif f.is_file():need(f.read_text(encoding="utf8")==record,"record mismatch")
if __name__=="__main__":main()
