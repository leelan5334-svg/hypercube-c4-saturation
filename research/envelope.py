"""Sharp constant of the *fixed* eight-line inequality.
All comparisons use exact rational arithmetic, no numerical optimiser.
"""
from pathlib import Path
from fractions import Fraction as F
from itertools import combinations
from math import isqrt
import json

def require(ok,why):
    if not ok:raise ValueError(why)

def pieces():
    D=json.loads((Path(__file__).resolve().parents[1]/'problems/CubeSquare/transfer/dense.json').read_bytes())
    unit=D['scale']**2
    a,b=F(D['alpha'],unit),F(D['beta'],unit)
    lines=[(F(row['b'],unit),F(row['z'],unit)) for row in D['lines']]
    require(len(lines)==8 and (a,b)==(F(38,25),F(1,2)),'parameters')
    points={F(0),F(1)}
    for (c,p),(d,q) in combinations(lines,2):
        if p==q:continue
        x=(d-c)/(p-q)
        if 0<x<1:points.add(x)
    for x in sorted(points):
        values=[c+p*x for c,p in lines];L=max(values)
        require(L>0,'positive envelope')
        yield x,L,L+F(1,2)+3*b-(2*a+3*b)*x,[i+1 for i,v in enumerate(values) if v==L]

def fits(g,c,L):
    return (g<=c) or (g-c)**2<=2*L

def bracket(c,L,digits):
    # Floor and strict upper enclosure of c + sqrt(2L) on a decimal grid.
    scale=10**digits
    m=isqrt((2*L*scale**2).numerator//(2*L*scale**2).denominator)
    n=(c*scale).__floor__()+m
    if fits(F(n+1,scale),c,L):n+=1
    lo,hi=F(n,scale),F(n+1,scale)
    require(fits(lo,c,L) and not fits(hi,c,L),'endpoint comparison')
    return lo,hi

def decimal(r,digits):
    q=r*10**digits
    require(q.denominator==1,'not on decimal grid')
    return str(q.numerator//(10**digits))+'.'+str(q.numerator%(10**digits)).zfill(digits)

def verify():
    pts=list(pieces());require(len(pts)==30,'breakpoint count')
    digits=18
    records=sorted((bracket(c,L,digits),x,L,c,ids) for x,L,c,ids in pts)
    (lo,hi),x,L,c,ids=records[0]
    require(hi<records[1][0][0],'nonunique minimum')
    require(all(fits(lo,p,z) for _,z,p,_ in pts),'global lower bound')
    require(not fits(hi,c,L),'local upper obstruction')
    require(F('4.10758')<lo<hi<F('4.10759'),'audit boundary')
    print('Exact rational endpoint comparisons at',len(pts),'points.')
    print('Only minimizer f =',x,'active lines',ids)
    print('g* =',c,'+ sqrt('+str(2*L)+')')
    print(decimal(lo,digits),'<= g* <',decimal(hi,digits))
    print('Next smallest checked endpoint starts at',decimal(records[1][0][0],digits))
    print('PASS. The fixed envelope covers 4.10758 but not 4.10759.')
    print('This calculation does not establish an upper bound on the graph invariant.')
if __name__=='__main__':verify()
