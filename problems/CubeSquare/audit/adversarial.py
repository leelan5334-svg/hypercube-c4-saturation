"""Independent counts and negative controls. Nothing in the released data is edited."""
from pathlib import Path
from tempfile import TemporaryDirectory
from itertools import combinations
from math import comb
from fractions import Fraction as F
from argparse import ArgumentParser
import json,subprocess,sys,copy
P=Path(__file__).resolve().parent;BASE=P.parent
def need(t,*why):
    if not t:raise ValueError(why)
def sub(m):
    x=m
    while True:
        yield x
        if x==0:return
        x=(x-1)&m
def counts():
    """Compute the enumerators without iterating over graphs.
    Expand a product of six exclusion factors and optional face marks."""
    V=range(8)
    E=[(x,y) for x,y in combinations(V,2) if (x^y).bit_count()==1]
    planes=[{x for x in V if x&k==a} for k in (1,2,4) for a in (0,k)]
    def mask(pred):return sum(1<<i for i,(x,y) in enumerate(E) if pred(x,y))
    faces=[mask(lambda x,y:x in C and y in C) for C in planes]
    counts=[[0]*13 for _ in range(4)]
    for active in range(256):
        pts={x for x in V if active>>x&1}
        for raw in (True,False):
            live=mask(lambda x,y:(x in pts or y in pts) if raw else (x in pts and y in pts))
            cand=[(f,-1) for f in faces if f&live==f]
            if raw:
                for C,z in zip(planes,faces):
                    if len(pts&C)==2 and (z&live).bit_count()==3:cand.append((z&live,1))
            for v in sub((1<<len(cand))-1):
                required=0;sgn=1
                for j,(w,t) in enumerate(cand):
                    if v>>j&1:required|=w;sgn*=t
                r=required.bit_count();u=live.bit_count()-r
                for i in range(u+1):
                    q=sgn*comb(u,i)
                    if raw:counts[3][r+i]+=q*2**(8-len(pts))
                    else:
                        counts[0][r+i]+=q*(active==255)
                        counts[1][r+i]+=q
                        counts[2][r+i]+=q*2**len(pts)
    need(list(map(sum,counts))==[2902,10487,1375665,2595622],"totals",counts)
    # This independent polynomial also predicts the histogram, not only its sum.
    lines=(P/"cubes.txt").read_text(encoding="utf8").splitlines()
    old=[[int(x) for x in l.rstrip(".").split()[1:]] for l in lines if l.startswith("Histogram ")]
    need(old==[counts[0],counts[2],counts[3]],"inclusion-exclusion mismatch")
    return ["PASS. Six-face inclusion-exclusion and optional marks, no graph enumeration. All three native histograms agree by edge count.",
            "Totals for graphs, binary supports, coloured supports and marked base cases "+str(list(map(sum,counts)))+"."]
def quadratics(doc):
    # Reparameterize by t instead of testing line crossings in f.
    n=doc["scale"]**2
    a,b,g=[F(doc[k],n) for k in ("alpha","beta","g")]
    need((a,b,g)==(F(38,25),F(1,2),F(205379,50000)),"constants")
    Y=g-3*b;h=2*a+3*b
    pieces=[(F(q["b"],n),F(q["z"],n)/h) for q in doc["lines"]]
    cuts=[F(0)]+[k for _,k in pieces]+[F(1)]
    out=[]
    for j,(l,r) in enumerate(zip(cuts,cuts[1:])):
        need(0<=l<r<=1,l,r)
        # On the interior intervals interpolate two lines to the desired slope h*t.
        # At the left end take f=0 as the worst case. At the right end take f=1.
        if j==0:A,B=pieces[0][0],-Y
        elif j==len(pieces):A,B=pieces[-1][0]+h*l,-(Y+h)
        else:
            p,q=pieces[j-1][0],pieces[j][0]
            s=(q-p)/(r-l)
            A,B=p-s*l,s-Y
        # (A+B*t)*(1-t)+t/2 >= 0.
        aa,bb,cc=-B,B-A+F(1,2),A
        def value(x):return aa*x*x+bb*x+cc
        candidates=[l,r]
        if aa>0 and l<-bb/(2*aa)<r:candidates.append(-bb/(2*aa))
        gap=min(map(value,candidates))
        need(gap>=0,"interpolation failed",j,l,r,gap)
        out.append((gap,j))
    # Test the alleged higher number at one specific rational pair.
    f=F(1,220);t=F(141,250);trial=F(411,100)
    maxvalue=max(y+h*k*f for y,k in pieces)
    difference=t*(trial-3*b+h*f)-t/(2*(1-t))-maxvalue
    need(difference>0,"negative control did not fail",difference)
    return [f"PASS. Nine rational quadratic bounds cover the entire t interval. Least scaled margin {min(out)[0]}.",
            f"REJECT as expected. Replacing g by 4.11 in these SAME eight lines fails at f={f}, t={t}, by {difference}."]
def controls(doc):
    out=[]
    with TemporaryDirectory(prefix="negative-cube-") as folder:
        tmp=Path(folder)
        for name in ("check_dense.py","check_dense_pairs.py"):
            (tmp/name).write_bytes((BASE/"transfer"/name).read_bytes())
        for kind in ["coefficient","norm","envelope"]:
            bad=copy.deepcopy(doc)
            if kind=="coefficient":
                # Raising the intercept helps the envelope but invalidates at least one local score.
                bad["lines"][0]["b"]+=bad["scale"]**2//100000
            elif kind=="norm":
                v=next(iter(bad["lines"][0]["v"][0].values()))
                v[0]=100*bad["scale"]
            else:bad["g"]=411*(bad["scale"]**2//100)
            (tmp/"dense.json").write_text(json.dumps(bad),encoding="utf8")
            names=("check_dense.py","check_dense_pairs.py") if kind=="coefficient" else ("check_dense.py",)
            for name in names:
                res=subprocess.run([sys.executable,"-B","-X","utf8",str(tmp/name)],cwd=tmp,
                    stdin=subprocess.DEVNULL,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding="utf8")
                error=res.stdout.splitlines()[-1] if res.stdout else ""
                indication={"coefficient":("negative","ArithmeticError"),"norm":("norm cap",),"envelope":("uncovered point",)}[kind]
                need(res.returncode!=0 and any(k in error for k in indication),"negative control",name,kind,error)
                out.append(f"REJECT as expected. {name}, corrupted {kind}. {error[:170]}")
    return out
def main():
    p=ArgumentParser();p.add_argument("--record",action="store_true");args=p.parse_args()
    doc=json.loads((BASE/"transfer/dense.json").read_text(encoding="utf8"))
    lines=counts()+quadratics(doc)+controls(doc)
    report="\n".join(lines)+"\n";print(report,end="")
    out=P/"adversarial.txt"
    if args.record:out.write_text(report,encoding="utf8")
    elif out.is_file():need(out.read_text(encoding="utf8")==report,"result differs")
if __name__=="__main__":main()
