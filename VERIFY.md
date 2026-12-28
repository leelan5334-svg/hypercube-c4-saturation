# 复核与复现

## 本轮重新核验的内容

本轮从新的项目对象目录编译。代码和原问题分开审查。检查用的 Lean 版本是 4.36.0，提交 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`，Mathlib 提交为 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。依赖项版本见[锁文件](problems/CubeSquare/lean/lake-manifest.json)。

- [定理清单](review/roots.txt)共 197 项，导出中每项都有证明体。检查程序为 nanoda_bin, leanchecker, leanchecker-paranoid, lean4lean。
- 允许的公理仅有 `propext`、`Classical.choice` 和 `Quot.sound`。这些程序核对同一份导出，不能当作独立审稿。
- [本轮重建日志摘要](review/checks.txt)和[有限检算输出](review/computations.txt)分别保存。导出原文件可重建，不随仓库分发。它的 SHA-256 为 `91ad0477e8b5a82a615502ed2f0b23738d134dcf6922292caf1d8a3973c871e9`。

重建原始三块构造和三轮加强下界，共 197 项指定定理。另从 44 份输入重算 17 份报告，包含全部 6561 种空边集标记、11,005,320 条三维局部不等式和四维辅助枚举。19 项补充 Lean 检查包含带前提归约，不等于最强渐近界已经端到端形式化。

使用 C++17 编译器和 Python 运行组合证书。完整 Lean 证明仅覆盖下界 4.0506698 与上界 4.5。先在独立目录对 197 项导出运行四程序，再于本仓库重建、核对导出指纹并重放。[独立仓库的四程序复验](review/standalone-replay.txt)另存。旧的两份主包与本次精度补充的目标不同。八条直线的局部不等式不在这次 197 项中。

## 重现

**快速核对。** 在根目录执行 `python -B -X utf8 tools/check_package.py`。脚本核对 [MANIFEST.sha256](MANIFEST.sha256)、仓库内相对链接及选定数值例子。无需网络。校验和只用于核对内容一致性。

**一般证明。** 安装 Git 和指定版本的 Lean。在 `problems/CubeSquare/lean` 准备锁定的包和编译缓存，可运行 `lake exe cache get`。也可把环境变量 `PREP_LEAN_PROJECT` 设为已有相同版本的环境目录，其下须有 `.lake/packages`。`REPLAY_BIN` 可指定包含 leanexport 和检查程序的 Lean 发行版 bin 目录。

回到仓库根目录，从以下两条中任选一条。第一条仅用 leanchecker 重放，第二条执行本次登记的所有程序。`--replay none` 仍会编译、导出并检查定理与公理清单，但跳过外部内核重放。首次运行时不要加 `--reuse-build` 或 `--reuse-export`。

~~~text
python -B -X utf8 tools/check_lean.py
python -B -X utf8 tools/check_lean.py --replay all
~~~

**补充计算。** 从根目录进入项目目录后可运行下列单项核查。若核对 PDF，需安装 pypdf 和 pdfplumber。个别枚举可能花费较长时间。复核记录所用系统为 Windows，未声称已经在其他操作系统执行过同一套流程。

~~~text
cd problems/CubeSquare
python -B -X utf8 audit/boundary.py
python -B -X utf8 audit/empty_case.py
python -B -X utf8 audit/reproduce.py --lean
python -B -X utf8 tools/sharp_paper.py
~~~

文件组织和相对路径为独立仓库调整过，Lean 证明源码与复核输入逐字节核对。运行产生的 .build 文件均不纳入版本控制。

## 对八条直线的补充检查

在仓库根目录运行以下命令。两种检查分别按红端点比例和连续参数分段，见[精度说明](research/precision.md)。

~~~text
python -B -X utf8 research/envelope.py
python -B -X utf8 research/check_envelope.py
~~~

[新增 Lean 文件](research/Envelope.lean)显式写出八个前提。程序核对其与原数据中的系数相同，并分别检查 18 位有理下端、上端反例和计费不等式。这里只增加三个代数声明，未把局部穷举或极限推理包装成内核已验收的证明。
