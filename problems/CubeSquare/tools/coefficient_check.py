"""Cross-check both written certificates, the Lean tables, and the Python verifier."""
from argparse import ArgumentParser
from pathlib import Path
import re

from cube_certificate import H, ROOTS, audit_matrix, check

BASE=Path(__file__).resolve().parents[1]

def read(path):
    return (BASE/path).read_text(encoding="utf-8")

def article_tables():
    tex=read("paper/three-face-bound.tex")
    tabulars=re.findall(r"\\begin\{tabular\}\{r\|rrrrrrrr\}(.+?)\\end\{tabular\}",tex,re.S)
    check(len(tabulars)==2,"TeX table count")
    blocks=[]
    for t in tabulars:
        head,rows=t.split(r"\hline")
        check(head.strip().rstrip("\\").replace("$","").split("&")[1:]==["A","L","R","l","r","P_0","M_0","W"],"column order")
        parsed=[]
        for row in rows.splitlines():
            if not row.strip(): continue
            parsed.append([int(a.strip("$\\ ")) for a in row.split("&")[1:]])
        blocks.append(parsed)
    return blocks

def note_tables():
    text=read("三维面下界.md")
    blocks=re.findall(r"~~~text\n(.*?)\n~~~",text,re.S)
    return [[[int(x) for x in row.split()] for row in block.splitlines()] for block in blocks]

def lean_tables():
    data=read("lean/CubeFlags/Table.lean")
    labels="ALRlrPMW"
    hrows=re.findall(r"^  \| \.(\w), \.(\w) => (-?\d+)$",data,re.M)
    check(len(hrows)==64,"Lean score matrix")
    values={(a,b):int(x) for a,b,x in hrows}
    scores=[[values[a,b] for b in labels] for a in labels]
    gram=[]
    for j in range(4):
        block=data.split(f"def v{j} : Tag → ℤ",1)[1].split("\n\n",1)[0]
        entries=re.findall(r"^  \| \.(\w) => (-?\d+)$",block,re.M)
        check(len(entries)==8,"Lean Gram row")
        vec=dict(entries)
        gram.append([int(vec[key]) for key in labels])
    return [scores,gram]

def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument("--record",action="store_true")
    args=p.parse_args()
    audit_matrix()
    for where,blocks in [("TeX",article_tables()),("Chinese note",note_tables()),("Lean",lean_tables())]:
        check(blocks==[H,ROOTS],where+" disagrees with the integer verifier")
    # Coefficients of 1, w, w^2, w^3 on setting d=1 by homogeneity.
    def multiply(p,q):
        terms=[0]*(len(p)+len(q)-1)
        for a,x in enumerate(p):
            for b,y in enumerate(q):terms[a+b]+=x*y
        return terms
    def factored(a,b,r,s):
        return multiply(multiply([a,b],[a,b]),[r,s])
    check(factored(3,-8,800,-800)==[7200,-45600,89600,-51200],"middle edges")
    check(factored(-1,2,22320,4320)==[22320,-15840-69120,72000,17280],"first tangent")
    check(factored(-1,3,9280,1920)==[9280,15360-69120,72000,17280],"second tangent")
    check(69120+45600-56976==57744==401*144 and 57744+15840==511*144,"projection")
    check(3*60000+23040==1410*144,"diagonal")
    d,b=267398900,16352
    check(401*b*d==4*(100*b*d+511*(2*b+4*b*b+4*d))+1410*b,"finite threshold")
    lines=["PASS. All 64 score entries and 32 square coefficients agree in the Chinese and English sources, Lean and Python.",
           "PASS. All three polynomial identities, the projection coefficients and the diagonal loss match.",
           f"PASS. The rational bound equals 4 at d={d}, b={b}."]
    text="\n".join(lines)+"\n"
    print(text,end="")
    record=BASE/"verification/coefficients.txt"
    if args.record:record.write_text(text,encoding="utf-8")
    elif record.is_file():check(record.read_text(encoding="utf-8")==text,"Check record changed")

if __name__=="__main__":main()
