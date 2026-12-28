# 超立方体的四环饱和数

**C4 saturation in the hypercube** · 2026-12-28 复核版

记 $s(d)$ 为超立方体 $Q_d$ 中极大无四环生成子图的最少边数，$u_d=s(d)/2^d$。当前计算机辅助证明给出

$$
4.10758\le\liminf_{d\to\infty}u_d\le\limsup_{d\to\infty}u_d\le4.5.
$$

**读数时请区分证明强度。** 从原题定义开始的完整 Lean 下界是 4.0506698，上界是 4.5。4.10758 使用整数证书、转移证明和局部 Lean 检查。极限存在性仍待证明。六份无效浮点矩阵只作为失败对照保留。

### 复核补充 · 现有证书的精度

[固定八条直线时的精确上限](research/precision.md)落在 $[4.107589624017735627,4.107589624017735628)$。沿用原有的局部枚举和转移定理可以取得这一精度的下界。补充的三个 Lean 声明只检查连续不等式的左端、右端反例和计费合并。因此依旧不能把它按五位小数向上写成 4.10759。原始主记录和四程序复验的强度不变。

## 阅读顺序

[中文成果摘要](RESULTS.md) · [复核记录和复现方法](VERIFY.md) · [下一步的研究价值](RESEARCH.md)

[程序纠错报告](problems/CubeSquare/audit/README.md) · [最强渐近下界](problems/CubeSquare/transfer/README.md) · [转移证明](problems/CubeSquare/transfer/局部化与转移.md) · [有限维公式](problems/CubeSquare/coupled/双重计数.md) · [相对平均度](problems/CubeSquare/relative/README.md) · [全维上界](problems/CubeSquare/全维数上界.md) · [形式化总定理](problems/CubeSquare/lean/CubeIncidence/Answer.lean) · [较早的 4.02 版英文稿](problems/CubeSquare/output/pdf/cube-bounds.pdf)

[最强下界的适用范围](problems/CubeSquare/transfer/README.md) · [旧探索矩阵的反例](problems/CubeSquare/audit/empty_case.txt)

## 怎样检查

仓库根目录使用 Python 3.11 或更新版本运行下列命令。第一条仅依赖标准库。第二条需要固定版本的 Lean 4.36.0、Mathlib 和对应检查程序。

~~~text
python -B -X utf8 tools/check_package.py
python -B -X utf8 tools/check_lean.py --replay all
~~~

[本轮检查记录](review/checks.txt)包含 197 项具名定理的导出指纹和 4 个检查程序对相同证明项的验收结果。[有限计算](review/computations.txt)另列。证明的范围以数学定义及实际导出的声明为准。

研究、证明整理和代码有 AI 参与。本记录不作首创性、平台验收或同行评审认定。相关出处随各篇正文列出。[依赖许可](licenses)保留原有归属。

## 使用许可与署名

原创代码和 Lean 证明采用 [Apache-2.0](LICENSE)，原创论文、图表与说明采用 [CC BY 4.0](legal/CC-BY-4.0.txt)。两者都允许商用、修改和再分发。第三方材料沿用原许可。

> [hypercube-c4-saturation](https://github.com/leelan5334-svg/hypercube-c4-saturation) · 超立方体的四环饱和数 · 未修改

改编时请将“未修改”换成“已修改”并简述改动。参见[署名示例与第三方来源](ATTRIBUTION.md)、[代码署名声明](NOTICE)和[引用信息](CITATION.cff)。
