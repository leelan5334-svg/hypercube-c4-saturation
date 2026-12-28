"""Check the diagonal cost one square at a time."""
from check import table,flag,valid,canmark,need,W,BASE,product,pack
from fractions import Fraction as Q
from argparse import ArgumentParser

def bounds(raw):
    maximum=Q(0);witness=None;cnt=0
    names=table["base" if raw else "layers"]
    for c in product(range(3),repeat=4):
        for e in product(range(2),repeat=4):
            if not valid(c,e,raw):continue
            for m in range(1+int(raw and canmark(c,e))):
                cost=0;cnt+=1
                for i in range(4):
                    t=c[i:]+c[:i];s=e[i:]+e[:i]
                    for u,v in ((t,s),((t[1],t[0],t[3],t[2]),(s[0],s[3],s[2],s[1]))):
                        f=flag(u,v,m,raw)
                        if f is not None:cost+=sum(k*k for k in names[f[0]][f[1]])
                amount=sum(e) if raw else sum(x!=0 for x in c)
                need(cost==0 or amount>0,"zero support")
                if amount and cost>maximum*amount*2*W:
                    maximum=Q(cost,amount*2*W);witness=(pack(c),pack(e),m)
    return cnt,maximum,witness
def run():
    lines=[]
    for raw in (True,False):
        n,k,w=bounds(raw)
        lines.append(f"{'Raw' if raw else 'Projected'}. {n} labelled faces. Maximum diagonal cost per {'edge' if raw else 'active vertex'} {k} at {w}.")
    return lines
if __name__=="__main__":
    p=ArgumentParser(description=__doc__);p.add_argument("--record",action="store_true");args=p.parse_args()
    report="\n".join(run())+"\n"
    print(report,end="")
    f=BASE/"diagonal.txt"
    if args.record:f.write_text(report,encoding="utf8")
    elif f.is_file():need(f.read_text(encoding="utf8")==report,"diagonal log")
