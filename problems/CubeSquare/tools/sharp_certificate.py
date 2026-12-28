"""Integer certificate for the 4.02 lower bound. Uses only the Python standard library."""
from itertools import product
from collections import Counter
from pathlib import Path
from argparse import ArgumentParser
ROOT=Path(__file__).resolve().parents[1]
# Types A,L,R,l,r,P,M,W. Order of the three bits is first side, other side, parallel.
BITS=[(1,1,0),(1,0,1),(0,1,1),(1,0,0),(0,1,0),(0,0,1),(0,0,0),(0,0,0)]
ROOTS=[
 [212,-205,-205,178,178,0,126,0],
 [-937,445,445,-72,-72,0,3202,0],
 [0,-892,892,1137,-1137,0,0,0],
 [-877,-1958,-1958,-1270,-1270,-306,-288,2580]]
H=[
 [-6160560,-848384,-848384,-810633,-810633,5016870,8006218,-3549708],
 [-848384,-1925146,2007082,1540406,1852898,7222059,5858243,1775247],
 [-848384,2007082,-1925146,1852898,1540406,7222059,5858243,1775247],
 [-810633,1540406,1852898,1795,4928233,7432587,7663563,207],
 [-810633,1852898,1540406,4928233,1795,7432587,7663563,207],
 [5016870,7222059,7222059,7432587,7432587,10263546,10269054,49062],
 [8006218,5858243,5858243,7663563,7663563,10269054,5558,2622],
 [-3549708,1775247,1775247,207,207,49062,2622,1582]]
REV=[0,2,1,4,3,5,6,7]

def check(ok,msg):
    if not ok:
        raise ValueError(msg)

def audit_matrix():
    for i,j in product(range(8),repeat=2):
        a,b,_=BITS[i]
        u,v,_=BITS[j]
        wa,wb=int(i==7),int(j==7)
        val=10357182-2535975*(a+b+u+v)-2340900*(a*u+b*v)-11097600*(wa+wb)+18496000*wa*wb
        check(H[i][j]+sum(row[i]*row[j] for row in ROOTS)==val,("Gram",i,j))
        check(H[i][j]==H[j][i]==H[REV[i]][REV[j]]>=-6200000,("symmetry",i,j))
        check(4590*wa-2040 <= ROOTS[3][i],("last square",i))
        if i<6:check(H[i][7]<=H[i][6],"admissible mark")
    check(min(H[a][b] for a,b in product((6,7),repeat=2))==1582,"minimum")

def missing(bits):
    a,b,c=bits
    if not c:return (0,0)
    if a and b:return (-1,-1)
    return (5*a,5*b)

def local():
    # Use actual unordered pairs, independent of any table of labelled cube types.
    directions=(1,2,4)
    edges=[(x,y) for x in range(8) for y in range(x+1,8) if (x^y) in directions]
    faces=[{e for e in edges if all((x&k)==side for x in e)} for k in directions for side in (0,k)]
    check(len(edges)==12 and all(len(f)==4 for f in faces),"host")
    histogram=Counter()
    least=10**9
    configs=0
    for mask in range(4096):
        graph={e for i,e in enumerate(edges) if mask>>i&1}
        if any(f<=graph for f in faces):continue
        histogram[len(graph)]+=1
        active={x for e in graph for x in e}
        def has(x,y):return int((min(x,y),max(x,y)) in graph)
        def types(x,y,j):
            u,v=x^j,y^j
            return (has(x,u),has(y,v),has(u,v))
        laws=[0]
        for x,y in edges:
            j,k=[t for t in directions if t!=(x^y)]
            one,two=types(x,y,j),types(x,y,k)
            if (x,y) in graph:
                def options(bits,l):
                    if (x^l) not in active and (y^l) not in active:
                        return [6,7]
                    return [BITS.index(bits)]
                terms=[H[r][s] for r in options(one,j) for s in options(two,k)]
            else:
                terms=[-154031*sum(a*b for a,b in zip(missing(one),missing(two)))]
            laws=[a+b for a,b in product(laws,terms)]
        check(min(laws)>=0,("cube",mask,min(laws)))
        if mask:least=min(least,min(laws))
        configs+=len(laws)
    return histogram,least,configs

def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument("--record",action="store_true")
    args=p.parse_args()
    audit_matrix()
    counts,value,n=local()
    check(sum(counts.values())==2902 and n==4792 and value==414,"enumeration")
    lines=["PASS. All 64 integer matrix entries agree with the four-square decomposition.",
           "PASS. Checked all 4096 spanning edge sets of the three-cube.",
           f"Square-free by number of edges: {dict(sorted(counts.items()))}.",
           f"PASS. All {sum(counts.values())} square-free edge sets and {n} allowed decorations have nonnegative score.",
           f"Minimum score on nonempty square-free edge sets: {value}.",
           "This is the finite local certificate. No floating-point arithmetic or solver is used."]
    text="\n".join(lines)+"\n"
    print(text,end="")
    target=ROOT/"verification/sharp-certificate.txt"
    if args.record:target.write_text(text,encoding="utf-8")
    elif target.is_file():check(target.read_text(encoding="utf-8")==text,"log differs")

if __name__=="__main__":main()
