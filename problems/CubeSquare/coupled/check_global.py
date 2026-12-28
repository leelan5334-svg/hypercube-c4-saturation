"""Check the accounting identities, the finite cut and the polynomial certificate.

This file uses exact arithmetic. The graph checks are regression tests. The
general inequalities and their quantifiers are proved in 双重计数.md.
"""
from argparse import ArgumentParser
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations
from math import comb,ceil
from random import Random
from pathlib import Path
from check_pairs import prices,calc,faces,J,sides,planes,T,N as UNIT
from diagonal import bounds

def need(x,*message):
    if not x:raise ArithmeticError(message)
BASE=Path(__file__).resolve().parent
alpha,beta=Q(817,1000),Q(401,1000)
g0=Q(5093,1250);g=g0+Q(115854421,3000000000000)
A=Q(29,5);B=Q(578,5);D=Q(997,100)
offset=Q(1373,25);coef=49
def arithmetic():
    d=1300
    w0,w1=Q(2986,1000),Q(3521,1000)
    need(bounds(True)[1]<=w0 and bounds(False)[1]<=w1,"diagonal coefficients")
    need(-1+beta+w0*Q(d-1,d-2)+w1*Q(d-1,d-3)<=offset-coef,"decreasing diagonal cost")
    need(g==Q(12223315854421,3000000000000) and g+2*alpha+B/d<=A,"slope")
    need(2*A-2*alpha<=D and B<=2*A*D,"height")
    need(A*(d+12)<=6*d and A<6 and 2*D<=d//24+1,"degree cutoff")
    a=2*A*D;b=Q(coef,2)-a-A;c=Q(coef,2)-D+A
    need((a,b,c)==(Q(115652,1000),-Q(96952,1000),Q(2033,100)),"polynomial")
    disc=b*b-4*a*c;need(a>0 and disc<0,"uniform positivity")
    # Coefficient check on the monomials 1, u, ur, uv and u^2 v.
    lhs=[D,-A,A,0,2*A*D]
    first=[0,D-A,A,2*A*D,0]
    second=[D,-D,0,-2*A*D,2*A*D]
    need(lhs==[i+j for i,j in zip(first,second)],"exact slack identity")
    thresholds=[ceil((offset*k-B)/(g-k)) for k in [Q(4),Q(81,20),Q(407,100),Q(4074,1000)]]
    need(thresholds==[1399,4372,24315,246557],"finite thresholds")
    return [f"PASS. d >= 1300, diagonal costs, removal, quadratic discriminant {disc}, and g={g}.",
            f"First integer dimensions from this bound alone for 4, 4.05, 4.07, 4.074: {thresholds}."]
def edge(x,y):return (min(x,y),max(x,y))
def sample(d,seed):
    rng=Random(seed)
    bits=[1<<i for i in range(d)]
    host=[(x,x^i) for x in range(1<<d) for i in bits if not x&i]
    rng.shuffle(host);G=set()
    def closes(x,y):
        return any(edge(x,x^j) in G and edge(y,y^j) in G and edge(x^j,y^j) in G for j in bits if j!=x^y)
    for x,y in host:
        if not closes(x,y):G.add((x,y))
    for x,y in host:need(closes(x,y)==((x,y) not in G),"saturation")
    return bits,host,G
def tests(d,seed,cut,prune):
    bits,host,G=sample(d,seed)
    V=range(1<<d);ng=[set() for _ in V]
    for x,y in G:ng[x].add(y);ng[y].add(x)
    H={x for x in V if len(ng[x])>cut}
    p={h:len(ng[h]-H) for h in H};q={h:len(ng[h]&H) for h in H}
    P=sum(p.values());Q2=sum(q.values());R=2*len(G)-2*P-Q2
    marked={}
    for x,y in host:
        if x in H or y in H or (x,y) in G:continue
        for a in bits:
            u=x^a;v=y^a
            if u in H and v in H and x in ng[u] and y in ng[v] and v in ng[u]:
                marked[x,y]=(u,v,a);break
    S=2*len(marked)
    need(d*len(V)-S<=(2*cut+1)*R+2*d*len(H)-Q2,"deficit")
    need(S<=sum(p[h]*q[h] for h in H),"middle edge multiplicities")
    z={h:d*(p[h]+q[h])-2*A*p[h]*q[h] for h in H}
    off={h for h in H if z[h]>0} if prune else set()
    kept={(x,y) for x,y in G if (x in H or y in H) and x not in off and y not in off}
    retained={e:t for e,t in marked.items() if t[0] not in off and t[1] not in off}
    dr=len(G)-R//2-len(kept);s=2*len(retained)
    if prune:need(d*dr-A*(S-s)>=sum(max(k,0) for k in z.values())/2,"deletion")
    c={v:0 if v in H else 1 if sum(edge(v,u) in kept for u in ng[v])<=2 else 2 for v in V}
    sel={frozenset((x,y,u,v)) for (x,y),(u,v,a) in retained.items()}
    layers={a:{edge(u,v) for u,v,k in retained.values() if k==a} for a in bits}
    def active(h,a):
        return c[h^a] if h in H and edge(h,h^a) in kept else 0
    sp=[0,0,0];sr=[0,0,0]
    for a in bits:
        for x in V:sp[active(x,a)]+=1
        for h,l in layers[a]:
            sr[active(h,a)]+=1;sr[active(l,a)]+=1
    need(sr[0]==0 and sum(sr)==s and sp[1]+sp[2]==sum((x in H)!=(y in H) for x,y in kept),"colour counts")
    def cubes(directions):
        for a,b,f in combinations(directions,3):
            for u in V:
                if u&(a|b|f):continue
                yield (u,u^a,u^a^b,u^b,u^f,u^a^f,u^a^b^f,u^b^f)
    amount=0;raw_count=project_count=0;edges_raw=edges_proj=0
    for points in cubes(bits):
        col=tuple(c[v] for v in points)
        e=tuple(int(edge(points[x],points[y]) in kept) for x,y in J)
        m=tuple(int(frozenset(points[i] for i in f) in sel) for f in faces)
        need(calc(True,col,e,m)>=0,"raw score")
        edges_raw+=sum(e);raw_count+=sum(m)
        for cycle,es,up,others,around in planes:
            vs=[points[x] for x in cycle];a=vs[0]^points[others[0]]
            state=tuple(active(x,a) for x in vs)
            ed=tuple(int(edge(vs[i],vs[(i+1)%4]) in layers[a]) for i in range(4))
            need(ed==tuple(int(m[f] and not col[cycle[i]] and not col[cycle[(i+1)%4]]) for i,f in enumerate(around)),"raw-to-projection map")
            amount+=prices[state,ed]
    sub=0
    for a in bits:
        for points in cubes([b for b in bits if b!=a]):
            state=tuple(active(x,a) for x in points)
            ed=tuple(int(edge(points[x],points[y]) in layers[a]) for x,y in J)
            score=calc(False,state,ed,(0,)*6)
            need(score>=2*UNIT*(g-g0)*sum(ed),"strengthened projection")
            project_count+=sum(bool(x) for x in state);edges_proj+=sum(ed)
            for cy,es in zip(faces,sides):
                sub+=prices[tuple(state[i] for i in cy),tuple(ed[i] for i in es)]
    need(sub==(d-3)*amount,"price cancellation")
    need(edges_raw==len(kept)*comb(d-1,2) and raw_count==(d-2)*s//2,"raw multiplicity")
    need(project_count==(sp[1]+sp[2])*comb(d-1,3) and edges_proj==s*comb(d-2,2)//2,"projected multiplicity")
    term=alpha*((d-1)*sp[1]-2*sr[1])+beta*(3*sr[2]-(d-1)*sp[2])
    need(term<=2*alpha*(d*(len(V)-len(H))-s)+beta*(sp[1]+sp[2]),"endpoint potential")
    need(g*s<=(d-1)*len(kept)+term+Q(2986,1000)*Q(d-1,d-2)*len(kept)+Q(3521,1000)*Q(d-1,d-3)*(sp[1]+sp[2]),"aggregate")
    return s,dr,int(sp[1]>0 and sp[2]>0)
def main():
    par=ArgumentParser(description=__doc__);par.add_argument("--record",action="store_true");args=par.parse_args()
    lines=arithmetic();items=[]
    for d in [4,5,6]:
        for b in range(1,d+1):
            for yes in [False,True]:items.append(tests(d,1017+d,b,yes))
    detours,deleted,mix=[sum(a) for a in zip(*items)]
    need(detours and deleted and mix,"coverage")
    lines.append(f"PASS. {len(items)} graph/cut/deletion tests, {detours} retained detour orientations, {deleted} removed non-low edges, {mix} tests with both colours.")
    lines.append("PASS. Projection labels, marked faces, cube multiplicities, price cancellation, signs and degree costs.")
    msg="\n".join(lines)+"\n";print(msg,end="")
    f=BASE/"global.txt"
    if args.record:f.write_text(msg,encoding="utf8")
    elif f.is_file():need(f.read_text(encoding="utf8")==msg,"global report")
if __name__=="__main__":main()
