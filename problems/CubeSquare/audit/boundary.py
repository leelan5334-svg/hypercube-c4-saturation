"""An exact, explicit separating point for the next fifth decimal.
This tests the strength of the eight supplied lines, not the graph conjecture."""
from fractions import Fraction as F
from pathlib import Path
from argparse import ArgumentParser
import json
BASE=Path(__file__).resolve().parent
def verify():
    u=json.loads((BASE.parent/"transfer/dense.json").read_bytes())
    s=u["scale"]**2
    lines=[(F(p["b"],s),F(p["z"],s)) for p in u["lines"]]
    a=F(u["alpha"],s);b=F(u["beta"],s)
    x=F(20582416177,4540000000000);t=F(56383,100000)
    values=[c+w*x for c,w in lines]
    top=max(values)
    if not (0<x<1 and 0<t<1 and top==values[0]==values[1]):raise ArithmeticError("seam mismatch")
    def gap(g):return top-t*(g-3*b+(2*a+3*b)*x)+t/(2*(1-t))
    ok,fail=gap(F(410758,100000)),gap(F(410759,100000))
    if not ok>0>fail:raise ArithmeticError("wrong signs")
    return (f"f={x}, t={t}. Lines 1 and 2 attain the maximum {top}.\n"
            f"LHS minus required RHS at 4.10758 is {ok} > 0.\n"
            f"LHS minus required RHS at 4.10759 is {fail} < 0.\n"
            "The supplied lines do not imply 4.10759 by this envelope. This is not a graph counterexample.\n")
if __name__=="__main__":
    p=ArgumentParser();p.add_argument("--record",action="store_true");args=p.parse_args()
    text=verify();print(text,end="")
    out=BASE/"boundary.txt"
    if args.record:out.write_text(text,encoding="utf8")
    elif out.is_file() and text!=out.read_text(encoding="utf8"):raise ArithmeticError("record mismatch")
