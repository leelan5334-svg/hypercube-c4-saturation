"""Produce Lean numeral tables from the integer vectors. Every lookup is proved by reduction."""
import json
from itertools import product
from pathlib import Path

here=Path(__file__).resolve().parent
target=here.parent/"lean/CubeIncidence"
data=json.loads((here/"vectors.json").read_text(encoding="utf-8"))
assert data["scale"]==30000
columns=dict(zip(data["names"],data["vectors"]))
tones=['grey','red','blue']
off=18_000_000_000
def wing(i):
    return i%2,(i//2)%2,(i//4)%2,(i//8)%3,i//24
def rev(u):
    a,b,c,d,e=u
    return b,a,c,e,d
def value(x,y,e,t):
    if (not x and not y) or (e and not (x and y)):return (0,)*14
    if not x or (x==2 and y==1):
        x,y,t=y,x,rev(t)
    name="0rb"[x]+"0rb"[y]
    row=columns[name.upper() if e else name].get(''.join(map(str,t)),[])
    return tuple(row+[0]*(14-len(row)))
def weight(x,e):
    return ((0,1467000000,558000000),(0,333000000,1584000000))[e][x]
def cost(x,y,e,p,q):
    def dot(u,v):return sum(a*b for a,b in zip(u,v))
    a,b=int(p[3]+p[4]==0),int(q[3]+q[4]==0)
    reward=2850000000-2800000000*(a+b)+3200000000*a*b
    c=weight(x,e)+weight(y,e)+2*e*(reward-3645602820)
    c-=dot(value(x,y,e,p),value(x,y,e,q))
    c-=dot(value(y,x,e,rev(p)),value(y,x,e,rev(q)))
    assert 0<=off+c<2**36
    return off+c
def tree(xs,fmt,start=0):
    if all(x==xs[0] for x in xs):return fmt(xs[0])
    m=len(xs)//2
    return "(bif Nat.ble n "+str(start+m-1)+" then "+tree(xs[:m],fmt,start)+" else "+tree(xs[m:],fmt,start+m)+")"
def getrow(x,y,e,i):
    p=wing(i)
    return sum(cost(x,y,e,p,wing(j))<<(36*j) for j in range(72))
def make(name,kind,get,fmt):
    out=[];clauses=[]
    for x,y,e in product(range(3),range(3),range(2)):
        a,b,c=tones[x],tones[y],str(bool(e)).lower()
        label=f"{name}_{x}{y}{e}"
        values=[get(x,y,e,i) for i in range(72)]
        form=tree(values,fmt)
        key="n" if "Nat.ble" in form else "_n"
        out.append(f"noncomputable def {label} ({key} : ℕ) : {kind} :=\n  {form}\n")
        clauses.append(f"  | {a}, {b}, {c} => {label}")
    return "\n".join(out)+f"\nnoncomputable def {name} : Tone → Tone → Bool → ℕ → {kind}\n"+"\n".join(clauses)+"\n"
def main():
    s="""import CubeIncidence.Types

/-! The fast table uses 36 bits for each entry, with a fixed offset.
The kernel checks the relation with the vector rows in the next module. -/
namespace CubeSquare.Incidence
open Tone

"""
    s+=make('vectorAt','Vec',lambda x,y,e,i:value(x,y,e,wing(i)),lambda v:"zero" if not any(v) else "⟨"+','.join(map(str,v))+"⟩")
    s+="\n"+make('tableAt','ℕ',getrow,lambda x:hex(x))
    s+="""
noncomputable def vec (x y : Tone) (e : Bool) (p : Wing) : Vec := vectorAt x y e p.key

noncomputable def cell (x y : Tone) (e : Bool) (p q : Wing) : ℕ :=
  Nat.mod (Nat.shiftRight (tableAt x y e p.key) (36*q.key)) 68719476736

end CubeSquare.Incidence
"""
    (target/"Tables.lean").write_text(s,encoding="utf8",newline="\n")
    print(f"{len(s)} characters")
if __name__=="__main__":main()
