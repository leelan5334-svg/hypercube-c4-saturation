"""复算总览里的例子及其转录。只用标准库，不代替一般定理的证明。"""
from pathlib import Path
from fractions import Fraction as F
from math import ceil, isqrt, log, sqrt
from itertools import combinations, permutations
import re, json, gzip, csv

HERE=Path(__file__).resolve().parents[1]
P=HERE/'problems'
src=(HERE/'RESULTS.md').read_text(encoding='utf8')
if not __debug__:raise SystemExit('Run without -O')

g=F(12223315854421,3000000000000)
targets=list(map(F,('4','4.05','4.07','4.074')))
ds=[ceil((F('54.92')*v-F('115.6'))/(g-v)) for v in targets]
assert '| 充分维数 | '+' | '.join(map(str,ds))+' |' in src
def lower(d):return (g*d+F('115.6'))/(d+F('54.92'))
assert all(lower(d-1)<v<=lower(d) for v,d in zip(targets,ds))
raw=json.loads((P/'CubeSquare/transfer/dense.json').read_bytes())
scale=raw['scale']**2
lines=[(F(line['b'],scale),F(line['z'],scale)) for line in raw['lines']]
assert len(lines)==8
def env(x):return max(b+a*x for b,a in lines)
points={F(0),F(1)}
for (b,a),(v,w) in combinations(lines,2):
    t=(b-v)/(w-a)
    if 0<t<1:points.add(t)
def test(G):
    def margin(x):
        y=F(G)-F('1.5')+F('4.54')*x
        return 2*y-max(y+F(1,2)-env(x),0)**2
    return min(map(margin,points))
assert test('4.10758')>0>test('4.10759')
print('超立方体  有限界门槛为 '+'、'.join(map(str,ds))+f'。八直线包络的 {len(points)} 个分点在 4.10758 通过，在 4.10759 有反例。')

import runpy
runpy.run_path(str(HERE/"research/envelope.py"),run_name="__main__")
