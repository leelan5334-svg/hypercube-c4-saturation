"""Cross-check both written certificates, the Lean tables, and the Python verifier."""
from argparse import ArgumentParser
from pathlib import Path
import re
from fractions import Fraction as F

from sharp_certificate import H, ROOTS, audit_matrix, check

BASE=Path(__file__).resolve().parents[1]

def read(path):
    return (BASE/path).read_text(encoding="utf-8")

def article_tables():
    tex=read("paper/cube-bounds.tex")
    tabulars=re.findall(r"\\begin\{tabular\}\{r\|rrrrrrrr\}(.+?)\\end\{tabular\}",tex,re.S)
    check(len(tabulars)==2,"TeX table count")
    blocks=[]
    for t in tabulars:
        head,rows=t.split(r"\hline")
        check(head.strip().rstrip("\\").replace("$","").split("&")[1:]==["A","L","R_0","l","r","P_0","M_0","W"],"column order")
        parsed=[]
        for row in rows.splitlines():
            if not row.strip(): continue
            parsed.append([int(a.strip("$\\ ")) for a in row.split("&")[1:]])
        blocks.append(parsed)
    return blocks

def note_tables():
    text=read("四点零二下界.md")
    blocks=re.findall(r"~~~text\n(.*?)\n~~~",text,re.S)
    return [[[int(x) for x in row.split()] for row in block.splitlines()] for block in blocks]

def lean_tables():
    data=read("lean/CubeSharp/Table.lean")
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
    # These are homogeneous identities of degree at most three. After
    # setting d=1, four distinct rational evaluations prove each identity.
    scale=1530**2
    check(3*6200000+3916800<=10*scale and 25*154031<=3916800,"diagonal fees")
    check([scale*x for x in (F(1991,450),F(13,12),1,F(128,27),F(640,81))]==
          [10357182,2535975,2340900,11097600,18496000],"matrix normalization")
    for x in map(F,(-1,0,1,2)):
        B=F(14,3)*x-F(13,3)*x**2-2*x**3
        J=F(34,9)-F(256,27)*x+F(640,81)*x**2
        e=20*x-9
        check(F(1,2)-x*J==F(1,162)*(9-20*x)*(3-8*x)**2,"core identity")
        check(648000*(F(1,2)-x*J+x*(3*x-F(4,3))**2)==81+27*e+4803*e**2+89*e**3,"tail identity")
        check(9*(3-8*x)**2-32*(1-3*x)==(7-24*x)**2,"core slack")
        check(F(19,12)-F(7,6)*x-B==(2*x-1)**2*(x/2+F(19,12)),"first tangent")
        check(F(17,27)+F(10,9)*x-B==(3*x-1)**2*(2*x/9+F(17,27)),"second tangent")
        check(25*(2*x-1)**2-8*(3-10*x)==(1-10*x)**2,"first slack")
        check(25*(3*x-1)**2-3*(3-10*x)==(4-15*x)**2,"second slack")
    check(F(224,4374)>=F(3,60) and F(3,25)*F(17,27)>F(1,60) and F(8,25)*F(19,12)>F(1,60),"retained terms")
    g=F(14,3)+F(34,9)-F(1991,450)
    check(g==F(201,50) and 300*g==1206 and 300*(g+F(7,6))==1556,"projection")
    check(30*190>=1421*4 and 1421*19==26999 and 1421*12==2842*6,"high vertex recovery")
    check(2*1556-270==2842 and 2*4500==9000,"final coefficient")
    check(1556*(2*4000+21)<=150*4000*21 and 1556*2<150*21,"all d >= 4000")
    check(4000//21>=189 and F(30,4000)+F(9,10)<=F(7,6),"vertex budget")
    def lower(d):
        return F(201*d+1000,50*d+1500)
    check(lower(4999)<4==lower(5000)<lower(5001),"integer corollary")
    for d in (4000,4001,4999,5000,5001,10**12):
        check(lower(d)==F(201,50)-F(503,5*(d+30)),"fraction")
    lean=read("lean/CubeSharp/Answer.lean")
    check("(201*d+1000)*2^d ≤ (50*d+1500)*M" in lean and
          "(hd : 5000 ≤ d) : 4*2^d ≤ M" in lean,"conclusions")
    lines=["PASS. All 64 score entries and 32 square coefficients agree in the Chinese and English sources, Lean and Python.",
           "PASS. Exact normalization, diagonal bounds, seven polynomial identities, and all retained coefficients.",
           "PASS. Checked the cutoff inequalities for d >= 4000 and the rational threshold at 4999, 5000 and 5001.",
           "The number 5000 is where the displayed formula first gives 4. No claim of optimal dimension is made."]
    text="\n".join(lines)+"\n"
    print(text,end="")
    record=BASE/"verification/sharp-audit.txt"
    if args.record:record.write_text(text,encoding="utf-8")
    elif record.is_file():check(record.read_text(encoding="utf-8")==text,"Check record changed")
if __name__=="__main__":main()
