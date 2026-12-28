"""Reproduce an invalid exploratory price and test the released certificates.
The saved arrays are raw .npy members, not executable pickle files.
No NumPy or optimisation package is needed to recover the bad score.
"""
from argparse import ArgumentParser
from pathlib import Path
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
import ast,struct,json,importlib.util

HERE=Path(__file__).resolve().parent
OLD=HERE/"history"
def need(ok,*why):
    if not ok:raise ArithmeticError(why)
def diagonal(blob):
    need(blob.startswith(b"\x93NUMPY\x01\x00"),"unexpected array format")
    length=int.from_bytes(blob[8:10],"little")
    meta=ast.literal_eval(blob[10:10+length].decode("ascii"))
    n,m=meta["shape"]
    need(n==m==41 and meta['descr']=='<f8' and len(blob)==10+length+8*n*n,"array header")
    # Main diagonal has the same locations in row- and column-major order.
    return [F.from_float(struct.unpack_from("<d",blob,10+length+8*(n+1)*i)[0]) for i in range(n)]
def run():
    entries=json.loads((OLD/"witness.json").read_bytes())
    ix=entries["index"]
    need(entries["order"][ix]=="00011000" and ix==38 and len(set(entries["order"]))==41,"flag")
    need("for g in range(1,4096):" in (OLD/"centers.py.txt").read_text(encoding="utf8"),"original loop")
    report=["Historical failure. All eight vertices high. No retained edges and no marked faces.",
        "The base price and detour counts vanish. Every one of 12 roots has the same two identical wings.",
        "A valid price must give a nonnegative score. All 41 diagonal entries in each archived absent-HH block are positive."]
    for row in entries["data"]:
        f=OLD/(Path(row["source"]).stem+".npy")
        blob=f.read_bytes()
        need(sha256(blob).hexdigest()==row["saved_sha256"],"old array changed")
        diag=diagonal(blob)
        need(min(diag)>0,"positive diagonal")
        bad=-12*diag[ix]
        report.append(f"REJECT {row['source']} / {row['array']}. Exact score {bad} (about {float(bad):.12f}).")
    # Every raw empty cube must have zero score for the replacement
    # convention, independently of the statuses of the eight vertices.
    spec=importlib.util.spec_from_file_location("coupled_pair_check",HERE.parent/"coupled/check_pairs.py")
    test=importlib.util.module_from_spec(spec);spec.loader.exec_module(test)
    total=0
    for c in product([0,1,2],repeat=8):
        need(test.calc(True,c,(0,)*12,(0,)*6)==0,"replacement raw score",c)
        total+=1
    need(total==6561,"all three-colour assignments")
    report.append(f"PASS. Replacement raw certificate scores exactly zero on all {total} assignments with no edges.")
    report.append("The weighted transfer proof and relative-degree proof have no high-high absent-root block of this type.")
    return report
if __name__=="__main__":
    p=ArgumentParser(description=__doc__);p.add_argument("--record",action="store_true");a=p.parse_args()
    out="\n".join(run())+"\n";print(out,end="")
    f=HERE/"empty_case.txt"
    if a.record:f.write_text(out,encoding="utf8")
    elif f.is_file():need(f.read_text(encoding="utf8")==out,"mismatch")
