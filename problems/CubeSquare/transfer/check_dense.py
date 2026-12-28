"""An exact certificate for a two-colour degree inequality on arbitrary
subgraphs of Q_r. No external packages or optimisation software are used.

The same labelled Q_3 is evaluated for all lines at once. Integer lanes
are padded with a fixed positive offset, with carry checks on every entry.
"""
from argparse import ArgumentParser
from itertools import product, combinations
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
import json

HERE=Path(__file__).resolve().parent
PATH=HERE/"dense.json"
def need(ok,*why):
    if not ok:raise ValueError(why)
def unique(items):
    need(len(dict(items))==len(items),"duplicate key")
    return dict(items)
names=["RR","RB","BB","rr","rb","bb","r0","b0"]

def read():
    data=json.loads(PATH.read_bytes(),object_pairs_hook=unique)
    scale=data['scale'];need(type(scale) is int and scale>0,"scale")
    n=scale**2;alpha,beta,g=[data[k] for k in ('alpha','beta','g')]
    need(all(type(x) is int for x in [alpha,beta,g]) and 0<=beta<=n and alpha>=0,"parameters")
    need(data["names"]==names,"block order")
    v=data["lines"];maxnorm=0
    for row in v:
        need(len(row["v"])==8 and type(row["b"]) is int and type(row["z"]) is int,"coefficient")
        for t,U in enumerate(row['v']):
            allowed=set()
            for a,b,c in product((0,1),repeat=3):
                for x,y in product(range(3),repeat=2):
                    if (a and not x) or (b and not y) or (c and not x*y):continue
                    if (t>=6 and b) or (t<3 and a*b*c):continue
                    allowed.add(f"{a}{b}{c}{x}{y}")
            need(set(U)==allowed,t,"wrong set of flags")
            need(len(set(map(len,U.values())))==1,"dimension")
            for key,col in U.items():
                need(all(type(w) is int for w in col),"noninteger vector")
                maxnorm=max(maxnorm,sum(w*w for w in col))
    need(v and maxnorm<=12*n,"norm cap",maxnorm,n)
    return data,n,maxnorm

def envelope(data,n):
    # For f in [0,1] we need max_i (b_i+z_i f) >= (sqrt(Y)-sqrt(1/2))^2.
    # The left side is affine between consecutive crossings. The right side
    # is convex there. Evaluate the endpoints by rational inequalities.
    lines=[(Q(l['b'],n),Q(l['z'],n)) for l in data['lines']]
    a,b,g=[Q(data[k],n) for k in ['alpha','beta','g']]
    need(g-3*b>Q(1,2),"square root range")
    points={Q(0),Q(1)}
    for (h,j),(s,t) in combinations(lines,2):
        if j!=t:
            q=(s-h)/(j-t)
            if 0<q<1:points.add(q)
    margin=[]
    for f in sorted(points):
        y=g-3*b+(2*a+3*b)*f
        z=max(h+j*f for h,j in lines)
        diff=y+Q(1,2)-z
        gap=2*y-max(0,diff)**2
        need(gap>=0,"uncovered point",f,gap)
        margin.append((gap,f))
    return len(points),min(margin)

def labelled(data,n):
    lines=data["lines"];k=len(lines)
    def key(z):
        u,v,o,r,s=map(int,z)
        return u+2*v+4*o+8*r+24*s
    def rev(s):return s[1]+s[0]+s[2]+s[4]+s[3]
    # The score repeated over three incidences contributes 3*A(v) at a
    # vertex. Over an edge it subtracts 2*b and z for each red endpoint.
    weight=(0,n+data["alpha"],n-data["beta"])
    def dot(U,j,l):return sum(x*y for x,y in zip(U[j],U[l]))
    def rownum(x,y,e,j,l):
        if x==y==0:return [0]*k
        if y and (not x or y<x):
            x,y=y,x;j,l=rev(j),rev(l)
        p=5+x if not y else x+y-2+(0 if e else 3)
        vals=[]
        for row in lines:
            U=row["v"][p]
            v=weight[x]+weight[y]-e*(2*row['b']+((x==1)+(y==1))*row['z'])
            v-=dot(U,j,l)
            v-=dot(U,rev(j),rev(l)) if x==y else dot(U,j,l)
            vals.append(v)
        return vals
    bits=64;bias=1<<58;mask=(1<<bits)-1
    offsets=12*bias
    table=[None]*18
    for x,y,e in product(range(3),range(3),range(2)):
        if e and not (x and y):continue
        flags=[]
        for u,v,o in product(range(2),repeat=3):
            for r,s in product(range(3),repeat=2):
                if (u and not x*r) or (v and not y*s) or (o and not r*s) or e*u*v*o:continue
                flags.append(f"{u}{v}{o}{r}{s}")
        tab=[None]*(72*72)
        for j,l in product(flags,repeat=2):
            v=rownum(x,y,e,j,l)
            need(all(0<=u+bias and 12*(u+bias)<=mask for u in v),"lane width")
            tab[72*key(j)+key(l)]=sum((u+bias)<<(bits*i) for i,u in enumerate(v))
        table[6*x+2*y+e]=tab
    edges=[(i,j) for i,j in combinations(range(8),2) if i^j in (1,2,4)]
    def num(x,y):return edges.index((min(x,y),max(x,y)))
    side=[]
    for x,y in edges:
        args=[]
        for j in (1,2,4):
            if j==x^y:continue
            args.append((x^j,y^j,num(x,x^j),num(y,y^j),num(x^j,y^j)))
        side.append((x,y,*args))
    squares=[sum(1<<i for i,p in enumerate(edges) if all(x&b==c for x in p)) for b in (1,2,4) for c in (0,b)]
    need(all(x.bit_count()==4 for x in squares),"face geometry")
    totals=[0]*13;graphs=0
    worst=[mask]*k;arg=[None]*k
    for m in range(4096):
        if any(m&s==s for s in squares):continue
        graphs+=1
        on=[m>>j&1 for j in range(12)];num_edges=sum(on)
        choices=[(0,1,2)]*8;lookup=[]
        for t,(x,y,(a,b,c,d,e),(p,q,f,h,l)) in enumerate(side):
            if on[t]:choices[x]=choices[y]=(1,2)
            j=72*(on[c]+2*on[d]+4*on[e])+on[f]+2*on[h]+4*on[l]
            lookup.append((x,y,on[t],a,b,p,q,j))
        for s in product(*choices):
            z=0
            for x,y,on0,a,b,p,q,j in lookup:
                z+=table[6*s[x]+2*s[y]+on0][j+576*s[a]+1728*s[b]+8*s[p]+24*s[q]]
            totals[num_edges]+=1
            if not any(s):
                need(z==sum(offsets<<(bits*i) for i in range(k)),"empty case")
                continue
            for i in range(k):
                sc=(z&mask)-offsets;z>>=bits
                if sc<worst[i]:
                    worst[i]=sc;arg[i]=(m,s)
                    need(sc>=0,"negative",i,m,s,sc)
    need(graphs==2902 and sum(totals)==1375665,"enumeration counts")
    return graphs,totals,worst,arg

def main():
    p=ArgumentParser(description=__doc__);p.add_argument("--record",action="store_true");args=p.parse_args()
    data,n,maxnorm=read()
    cnt,(margin,tight)=envelope(data,n)
    report=["Weights SHA-256 "+sha256(PATH.read_bytes()).hexdigest()+".",
            f"g = {Q(data['g'],n)}, alpha = {Q(data['alpha'],n)}, beta = {Q(data['beta'],n)}.",
            f"PASS. {len(data['lines'])} lines, exact norm cap 12. Maximum squared norm {Q(maxnorm,n)}.",
            f"PASS. Continuous envelope at all {cnt} distinct endpoints and crossings. Smallest squared-test slack {margin} at f={tight}."]
    graphs,totals,worst,arg=labelled(data,n)
    report+= [f"PASS. Checked {graphs} labelled square-free cube graphs and {sum(totals)} admissible vertex labellings for every line.",
              f"By edge count {totals}. Total inequalities checked {sum(totals)*len(worst)}.",
              f"Nonempty-support minima in units of 1/{2*n}."]
    report.extend(f"Line {k+1}: {v} at {w}." for k,(v,w) in enumerate(zip(worst,arg)))
    out="\n".join(report)+"\n";print(out,end="")
    f=HERE/"dense.txt"
    if args.record:f.write_text(out,encoding="utf8")
    elif f.is_file():need(f.read_text(encoding="utf8")==out,"certificate report changed")
if __name__=="__main__":main()
