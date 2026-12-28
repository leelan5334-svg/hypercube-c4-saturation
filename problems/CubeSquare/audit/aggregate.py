"""Graph-level checks for the passage from an ordinary saturated graph to
weighted subcubes. No local scoring or search program is imported."""
from collections import Counter,defaultdict
from functools import cache
from itertools import combinations,product
from math import comb
from pathlib import Path
from argparse import ArgumentParser
from random import Random
from fractions import Fraction as F

HERE=Path(__file__).resolve().parent
def need(t,*why):
    if not t:raise ArithmeticError(why)
def edge(x,y):return (x,y) if x<y else (y,x)
def bits(d):return [1<<i for i in range(d)]
@cache
def cube(d):
    V=range(1<<d);I=bits(d)
    E=[(x,x+i) for x in V for i in I if not x&i]
    Q=[frozenset([edge(x,x+i),edge(x,x+j),edge(x+i,x+i+j),edge(x+j,x+i+j)])
       for i,j in combinations(I,2) for x in V if not x&(i|j)]
    aff={e:[] for e in E}
    for c in Q:
        for e in c:aff[e].append(c)
    return V,I,E,Q,aff

@cache
def faces(d,m):
    V,I,E,Q,aff=cube(d)
    out=[]
    for dirs in combinations(I,m):
        rest=tuple(j for j in I if j not in dirs)
        for pattern in product((False,True),repeat=d-m):
            base=sum(k for k,p in zip(rest,pattern) if p)
            points=frozenset(base+sum(k for k,p in zip(dirs,u) if p) for u in product((False,True),repeat=m))
            out.append((dirs,points))
    return out

def maximal(G,d):
    V,I,E,Q,aff=cube(d)
    return all(not c<=G for c in Q) and all(any(q-G=={e} for q in aff[e]) for e in set(E)-G)
def fill(d,seed):
    V,I,E,Q,aff=cube(d)
    choices=E.copy();Random(seed).shuffle(choices)
    G=set()
    for e in choices:
        if not any(c-G=={e} for c in aff[e]):G.add(e)
    need(maximal(G,d),"maximality")
    return G
def all3():
    V,I,E,Q,_=cube(3)
    for b in range(1<<len(E)):
        G={e for k,e in enumerate(E) if b>>k&1}
        if maximal(G,3):yield G
def good(V,I,H):
    return all(sum(x^i in H for i in I)<2 for x in V if x not in H)
def components(K,I,H):
    # Graph search first. No use of coordinate closure to find the components.
    todo=set(K)&H
    while todo:
        a=todo.pop();front=[a];component={a}
        while front:
            x=front.pop()
            fresh={x^i for i in I}&todo
            front.extend(fresh);component|=fresh;todo-=fresh
        axis={i for i in I if a^i in component}
        need(all({i for i in I if x^i in H}==axis for x in component),"inconsistent directions")
        need(len(component)==2**len(axis) and all(not (x^a)&(sum(I)-sum(axis)) for x in component),"not a face")
        yield component,axis
def geometry4():
    V,I,E,Q,aff=cube(4)
    allowed=set()
    bysize=Counter()
    for h in range(65536):
        H={x for x in V if (h>>x)&1}
        if not good(V,I,H):continue
        groups=list(components(V,I,H))
        for (a,_),(b,_) in combinations(groups,2):
            need(all((x^y).bit_count()>=3 for x in a for y in b),"separation")
        bysize[len(H)]+=1;allowed.add(h)
    # Independently form all packings of the 81 faces at mutual distance >= 3.
    sets=[pts for k in range(5) for dirs,pts in faces(4,k)]
    need(len(sets)==81,"face count")
    pack=set()
    def dfs(t,H):
        pack.add(sum(1<<x for x in H))
        for j in range(t,len(sets)):
            if all((x^y).bit_count()>=3 for x in H for y in sets[j]):dfs(j+1,H|sets[j])
    dfs(0,frozenset())
    need(allowed==pack,"classification mismatch")
    return f"PASS. All 65536 high sets on Q4. The {len(pack)} closed sets are exactly the separated subcube packings. By size {dict(sorted(bysize.items()))}."

def select(d,G,H):
    V,I,E,Q,aff=cube(d)
    adjacent=[set() for _ in V]
    for x,y in G:adjacent[x].add(y);adjacent[y].add(x)
    k=[len(adjacent[x]&H) if x not in H else 0 for x in V]
    b=max((len(adjacent[x]) for x in V if x not in H),default=0)
    P=sum(k);R=2*sum(x not in H and y not in H for x,y in G)
    Q2=2*sum(x in H and y in H for x,y in G)
    need(2*P+Q2+R==2*len(G),"handshake")
    paths=[]
    for x,y in set(E)-G:
        if x in H or y in H:continue
        # Select a witness by adjacency list intersection, independently of faces.
        choices=[(u,v) for u in adjacent[x]&H for v in adjacent[y]&H if v in adjacent[u]]
        if choices:
            h,l=min(choices)
            need((x^h)==(y^l) and (x^y)==(h^l),"three-step square")
            paths.append((x,y,h,l))
    nred=sum(sum(k[x]<=2 for x in p[:2]) for p in paths);nblue=2*len(paths)-nred
    pred=sum(t for t in k if t<=2);pblue=P-pred
    delta=d*(1<<d)-2*len(paths)
    need(delta<=(2*b+1)*R+2*d*len(H)-Q2,"missing directions")
    need((d-1)*pred-2*nred<=2*delta and 3*nblue-(d-1)*pblue<=pblue,"endpoint sums")
    return k,paths,(P,pred,pblue,nred,nblue)
def allfaces(d,G,H,ms):
    V,I,E,Q,aff=cube(d)
    k,paths,stats=select(d,G,H)
    P,pred,pblue,nred,nblue=stats
    totals=Counter()
    for m in ms:
        mass=red=blue=rr=bb=0
        facelist=faces(d,m)
        for dirs,K in facelist:
            eG=[(x,y) for x,y in G if x in K and y in K]
            pp=[p for p in paths if set(p)<=K]
            lo=[(x,y) if x not in H else (y,x) for x,y in eG if (x in H)!=(y in H)]
            r0=sum(k[x]<=2 for x,y in lo)
            s0=sum((k[x]<=2)+(k[y]<=2) for x,y,h,l in pp)
            mass+=len(eG);red+=r0;blue+=len(lo)-r0;rr+=s0;bb+=2*len(pp)-s0
            need(len(pp)<=(m-1)*len(eG),"path capacity")
            totals["faces"]+=1
            if not good(K,dirs,H):
                totals["bad"]+=1;continue
            totals["good"]+=1
            hit=0;sp=0;redpts=0;redends=0
            for C,S in components(K,dirs,H):
                r=len(S)
                internal={e for e in eG if set(e)<=C}
                assigned=0
                for a in set(dirs)-S:
                    Z={u for u in C if edge(u,u^a) in G}
                    need(all((u^a) not in H for u in Z),"not a spoke")
                    layer={edge(h,l) for x,y,h,l in pp if h in C and (h^x)==a}
                    need(layer<=internal and all(x in Z and y in Z for x,y in layer),"layer support")
                    sp+=len(Z);redpts+=sum(k[x^a]<=2 for x in Z)
                    redends+=sum((k[x^a]<=2)+(k[y^a]<=2) for x,y in layer)
                    assigned+=len(layer)
                    if layer:
                        totals["layers"]+=1
                        need(r>0 and len(layer)<=r*len(Z)//2,"dimension")
                need(assigned<=(m-r)*len(internal),"weighted middle capacity")
                hit+=assigned
            need((hit,sp,redpts,redends)==(len(pp),len(lo),r0,s0),"component accounting")
            totals["served_on_good"]+=hit
        B=comb(d-1,m-1);D=comb(d-2,m-2)
        need((mass,red,blue,rr,bb)==(B*len(G),B*pred,B*pblue,D*nred,D*nblue),"face normalizations")
        need((d-1)*D==(m-1)*B,"ordered and unordered counts")
    totals["pairs"]+=1;totals["paths"]+=2*len(paths)
    return totals
def check_rounds(d,G,m):
    # Check both parts of the bad-face bound separately at many cutoffs.
    V,I,E,Q,aff=cube(d);cells=faces(d,m)
    w=[sum(x in K and y in K for x,y in G) for _,K in cells]
    B=comb(d-1,m-1);need(sum(w)==len(G)*B,"mass")
    checks=0
    for bound in [1,2,3,max(1,d-2)]:
        H={x for x in V if sum(edge(x,x^i) in G for i in I)>bound}
        load=0
        for threshold in [max(1,d-1),max(1,d//2),3,2,1]:
            r={x:sum(x^a in H for a in I) for x in V}
            A={x for x in V if x not in H and r[x]>=threshold}
            touch=sum(value for value,(_,K) in zip(w,cells) if A&K);load+=touch
            rest=sum(value for value,(J,K) in zip(w,cells) if not A&K and not good(K,J,H))
            multiplicity=sum(comb(n,2) for x,n in r.items() if x not in H|A)*comb(d-2,m-2)
            need(rest<=m*(1<<(m-1))*multiplicity,"bad-face union bound")
            need(2*multiplicity<=threshold*d*len(H)*comb(d-2,m-2),"second moment")
            need(sum(r.values())==d*len(H) and len(A)*threshold<=d*len(H),"growth")
            H|=A;checks+=1
        need(load<=(1<<m)*B*len(G),"touch averaging")
    return checks
def main():
    p=ArgumentParser(description=__doc__);p.add_argument("--record",action="store_true");args=p.parse_args()
    out=[geometry4()]
    graphs=list(all3());hist=Counter(len(G) for G in graphs)
    totals=Counter()
    for G in graphs:
        for label in range(256):
            H={x for x in range(8) if label>>x&1}
            totals+=allfaces(3,G,H,[2,3])
    out.append(f"PASS. All {len(graphs)} saturated Q3 graphs, edge counts {dict(sorted(hist.items()))}, every one of 256 high-vertex sets and every 2- and 3-face.")
    steps=0;further=0
    for d in (4,5,6,7):
        V,I,E,Q,aff=cube(d)
        for seed in (0,17):
            G=fill(d,seed)
            degrees=[sum(edge(x,x^i) in G for i in I) for x in V]
            for b in range(d+1):
                H={x for x in V if degrees[x]>b}
                totals+=allfaces(d,G,H,range(2,d+1));further+=1
            for m in range(2,d+1):steps+=check_rounds(d,G,m)
    need(totals['served_on_good']>0 and totals['bad']>0,"nontrivial tests")
    out.extend([f"PASS. {further} further graph/cutoff checks on Q4 to Q7, all face dimensions from 2 upward, {steps} growth rounds.",
       f"Totals {dict(sorted(totals.items()))}.",
       "PASS. Missing-edge witnesses, both colour totals, normal directions, component sizes, projected supports, middle-edge capacities and face multiplicities."])
    msg="\n".join(out)+"\n";print(msg,end="")
    out=HERE/"aggregate.txt"
    if args.record:out.write_text(msg,encoding="utf8")
    elif out.is_file():need(out.read_text(encoding="utf8")==msg,"record")
if __name__=="__main__":main()
