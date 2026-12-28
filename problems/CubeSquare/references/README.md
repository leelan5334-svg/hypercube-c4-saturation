# 超立方体问题文献索引

[下载地址、页数和 SHA-256](sources.json) · [返回题目](../README.md)

| 顺序 | 原文和公开版本 | 关键页 |
|---|---|---|
| 1 | [Johnson、Pinto](https://arxiv.org/pdf/1406.1766v2#page=3) · [arXiv v2](https://arxiv.org/abs/1406.1766v2) | 第 3 页定理 3，第 11 至 13 页的双分块和修补构造。[第 12 页备注 6](https://arxiv.org/pdf/1406.1766v2#page=12)给出特殊维数上界。第 14 页定理 7 给出 $3/2-o(1)$ 的归一化下界 |
| 2 | [Morrison、Noel、Scott](https://arxiv.org/pdf/1408.5488v2#page=17) · [arXiv v2](https://arxiv.org/abs/1408.5488v2) | 第 17 页问题 4.1。第 2 页分别列出普通饱和和弱饱和结果，后者允许逐条补边 |
| 3 | [Discovery Net](https://arxiv.org/pdf/2612.06715v1#page=9) · [arXiv v1](https://arxiv.org/abs/2612.06715v1) | 第 9 页表格和免责声明。报告给出的候选下界常数为 $5183640/2874791\approx1.80314$，原文明确说明该表记录的是未独立审计的主张 |

其他入口包括 [Open Problem Garden](https://openproblemgarden.org/op/saturation_in_the_hypercube) 和 [AI Proof Watch](https://aiproofwatch.com/problems/hypercube-square-saturation)。[对称性限制下的稿件](https://zenodo.org/records/19475564)额外要求群不变性。查重应区分宿主为完全图、禁止子图为高维立方体、弱饱和、半饱和与本题的普通饱和。2026 年 12 月 27 日核对时未找到上述统一上界或极限存在性的公开完整证明。

## 补充核对

- [Hamburger、Kostochka 和 Sidorenko，1999 年](https://kostochk.web.illinois.edu/docs/2000/jgt1999HamSid.pdf#page=6)的定理 4 给出三步绕路子图至少有 $(3-o(1))2^d$ 条边。普通四环饱和一定满足三步绕路条件，所以这是适用的比较基准。原开题表第 3 行只记录报告原话。
- [Kabatiansky 和 Panchenko，1988 年](https://www.mathnet.ru/eng/ppi717)给出半径一最小覆盖密度趋于 1。[Östergård，1997 年](https://doi.org/10.1006/eujc.1996.0093)研究相应的染色分拆。三块构造用到的覆盖渐近式已有出处。
- [Morrison、Noel、Scott 问题 4.1](https://arxiv.org/pdf/1408.5488#page=17) 问的是极限存在性。当前证明夹住所有充分大维数的归一化边数，尚未证明收敛。
- [Tanaka 的精确距离分拆稿](https://hexagonmath.org/2612.04931v1)处理更一般的字母表和半径。这里仅需二元半径一情形。本文的有限域直线和矩阵构造在本项目内独立编译。
