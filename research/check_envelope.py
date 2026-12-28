"""Check the rational enclosure of the fixed envelope using two Lean scalar lemmas.
No software optimization, external downloads or modification of archived certificates.
"""
from pathlib import Path
from fractions import Fraction as F
from hashlib import sha256
from math import isqrt
import os,sys,re,json,subprocess,argparse,tempfile
from envelope import pieces, bracket, verify
HERE=Path(__file__).resolve().parent
P=HERE.parent/'problems/CubeSquare'
sys.path.insert(0,str(P/'tools'))
from prove import environment,require
def frac(x):return f'{x.numerator}/{x.denominator}'

def lean_text():
    vals=sorted((bracket(c,L,18),x,L) for x,L,c,_ in pieces())
    (lo,hi),x,L=vals[0]
    original=(P/'audit/Algebra.lean').read_text(encoding='utf8')
    letter=original.split('theorem raw_point')[0].replace('namespace CubeAudit','namespace SharperEnvelope')
    require('CubeAudit.' not in letter,'unexpected dependency')
    data=json.loads((P/'transfer/dense.json').read_bytes())
    shift=lo-F(data['g'],data['scale']**2)
    require(F(data['g'],data['scale']**2)==F(205379,50000),'original value')
    rows=re.findall(r'\(h\d : (\d+/\d+) \+ (\d+/\d+)\*f ≤ z\)',letter)
    require(len(rows)==8,'expected 8 affine hypotheses')
    for (b,m),item in zip(rows,data['lines']):
        require(F(b)==F(item['b'],data['scale']**2) and F(m)==F(item['z'],data['scale']**2),'different line')
    letter,n=re.subn(r'(refine part f t z \(\d+/\d+\) \()(\d+/\d+)(\) ht)',
                     lambda a:a[1]+frac(F(a[2])+shift)+a[3],letter)
    require(n==9,'expected 9 intervals in t')
    letter=letter.replace('130379/50000',frac(lo-F(3,2))).replace('205379/50000',frac(lo)).replace('800000 in','2500000 in')
    Y=hi-F(3,2)+F(227,50)*x
    scale=10**16; a=scale**2/(2*Y)
    t=1-F(isqrt(a.numerator//a.denominator),scale)
    require(0<t<1 and t*Y-t/(2*(1-t))>L,'no separating point')
    extra=['set_option maxHeartbeats 2500000 in','theorem obstruction : ∃ f t z : ℝ,',
           '    0 ≤ f ∧ f ≤ 1 ∧ 0 < t ∧ t < 1 ∧']
    extra+=['    '+b+' + '+m+'*f ≤ z ∧' for b,m in rows]
    extra+=['    z < t*('+frac(hi)+' - 3*(1/2) + (2*(38/25)+3*(1/2))*f) - t/(2*(1-t)) := by',
            '  refine ⟨'+frac(x)+', '+frac(t)+', '+frac(L)+', ?_⟩',
            '  norm_num','end SharperEnvelope','','#print axioms SharperEnvelope.envelope',
            '#print axioms SharperEnvelope.obstruction','#print axioms SharperEnvelope.combine','']
    return letter+'\n'.join(extra)
def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--generate',action='store_true')
    opts=cli.parse_args()
    verify()
    text=lean_text()
    src=HERE/'Envelope.lean'
    if opts.generate:src.write_bytes(text.encode('utf8'))
    require(src.read_bytes()==text.encode('utf8'),'standalone Lean file differs')
    print('Envelope.lean SHA-256',sha256(src.read_bytes()).hexdigest(),flush=True)
    cmd,env=environment(True)
    with tempfile.TemporaryDirectory() as d:
        env['LEAN_PATH']=os.pathsep.join([d,*env['LEAN_PATH'].split(os.pathsep)[1:]])
        p=subprocess.run([*cmd,'Envelope.lean'],cwd=HERE,env=env,capture_output=True,encoding='utf8',errors='replace')
        print(p.stdout,p.stderr)
        require(not p.returncode,'Lean did not accept both endpoints')
        reports=re.findall(r"'SharperEnvelope\.(\w+)' depends on axioms: \[([^\]]*)\]",p.stdout)
        require({n for n,_ in reports}=={'envelope','obstruction','combine'},'missing check')
        for _,val in reports:
            require(set(val.replace(' ','').split(','))<={'propext','Classical.choice','Quot.sound'},'untrusted dependency')
    print('PASS universal lower envelope, explicit upper obstruction and accounting. Scalar results only.')
if __name__=='__main__':main()
