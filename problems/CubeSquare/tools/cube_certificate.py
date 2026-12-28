"""Integer certificate for the local inequality. Uses only the Python standard library."""
from itertools import product
from collections import Counter
from pathlib import Path
from argparse import ArgumentParser
ROOT=Path(__file__).resolve().parents[1]
# Types A,L,R,l,r,P,M,W. Order of the three bits is first side, other side, parallel.
BITS=[(1,1,0),(1,0,1),(0,1,1),(1,0,0),(0,1,0),(0,0,1),(0,0,0),(0,0,0)]
ROOTS=[
 [0,-6,-6,16,16,0,1,0],
 [0,-60,60,100,-100,0,0,0],
 [12,-121,-121,-45,-45,0,-18,124],
 [-139,6,6,-5,-5,0,238,55],
]
H=[
 [-51769,-3378,-3378,-5819,-5819,20976,54274,-17667],
 [-3378,-5977,9863,13017,9657,38976,35376,8850],
 [-3378,9863,-5977,9657,13017,38976,35376,8850],
 [-5819,13017,9657,30,28670,38976,39340,31],
 [-5819,9657,13017,28670,30,38976,39340,31],
 [20976,38976,38976,38976,38976,56976,56976,12176],
 [54274,35376,35376,39340,39340,56976,7,1318],
 [-17667,8850,8850,31,31,12176,1318,175]]
REV=[0,2,1,4,3,5,6,7]

def check(ok,msg):
    if not ok:
        raise ValueError(msg)

def audit_matrix():
    for i,j in product(range(8),repeat=2):
        a,b,_=BITS[i]
        u,v,_=BITS[j]
        wa,wb=int(i==7),int(j==7)
        val=56976-18000*(a+b+u+v)-8640*(a*u+b*v)-44800*(wa+wb)+51200*wa*wb
        check(H[i][j]+sum(row[i]*row[j] for row in ROOTS)==val,("Gram",i,j))
        check(H[i][j]==H[j][i]==H[REV[i]][REV[j]]>=-60000,("symmetry",i,j))

def missing(bits):
    a,b,c=bits
    if not c:return (0,0)
    if a and b:return (-1,-1)
    return (4*a,4*b)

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
                terms=[-1440*sum(a*b for a,b in zip(missing(one),missing(two)))]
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
    check(sum(counts.values())==2902 and value>0,"enumeration")
    lines=["PASS. All 64 integer matrix entries agree with the four-square decomposition.",
           "PASS. Checked all 4096 spanning edge sets of the three-cube.",
           f"Square-free by number of edges: {dict(sorted(counts.items()))}.",
           f"PASS. All {sum(counts.values())} square-free edge sets and {n} allowed decorations have nonnegative score.",
           f"Minimum score on nonempty square-free edge sets: {value}.",
           "This is the finite local certificate. No floating-point arithmetic or solver is used."]
    text="\n".join(lines)+"\n"
    print(text,end="")
    target=ROOT/"verification/cube-certificate.txt"
    if args.record:target.write_text(text,encoding="utf-8")
    elif target.is_file():check(target.read_text(encoding="utf-8")==text,"log differs")

if __name__=="__main__":main()
