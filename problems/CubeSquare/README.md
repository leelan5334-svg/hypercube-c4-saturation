# 超立方体四环饱和数复核包

[本轮精度复核](../../research/precision.md)另列为补充，保留原始主记录。

先读 [程序复核报告](audit/README.md)。旧探索反例与修正后的搜索快照均保留在 audit 目录下。

[渐近下界](transfer/README.md) · [转移定理](transfer/局部化与转移.md) · [有限下界](coupled/双重计数.md) · [辅助结论](relative/README.md) · [上界](三块构造.md)

在本页所在的 problems/CubeSquare 目录运行 `python -B audit/reproduce.py`，另运行 `python -B audit/boundary.py`。Lean 审计可选，详见报告。完整 Lean 项目源码和复验记录随包提供，不含预编译工具、Mathlib、浮点搜索缓存或大型证明导出。
