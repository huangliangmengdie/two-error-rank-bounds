# 范数误差与整除误差并存时的矩阵秩下界

[英文论文](TwoErrorRank.pdf) · [LaTeX 源码](Manuscript/paper.tex) · [English](README.md) · [Lean 证明索引](Proof/README.md) · [计算核验](Verification/README.md)

**研究预印本 · 2026 年 12 月 13 日 · 尚未同行评审**

把目标矩阵分解为 $Y=2^{-b}Z+2^qG+E$。其中 $Z,G$ 为整数矩阵，整数 $b\ge0,q\ge1$，残差满足 $\|E\|_F\le\varepsilon\|Y\|_F$，$0\le\varepsilon<1$。我们问 $Z$ 的实矩阵秩最少能有多大。

**有限维改进。** 对共享指标乘积做矩阵展开，设原矩阵秩为 $r$。投影到近似矩阵的列空间，能精确扣除丢失维数已经占用的误差，得到

$$\operatorname{rank}Z\ \ge\ \frac{(1-\varepsilon^2)r}{q+b}\max\left\{q-\log_2(1+\varepsilon),\,q-1+\frac{1}{4\ln 2}\right\}.$$

第一项在 $r>0$ 且误差为正时严格提高了 [OpenAI《Arithmetic tensor geometry》所引版本定理 2.1](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf) 的实数下界。向上取整后两者可能相同。本文只研究单个切分的矩阵秩。关于相关的精确区间和另一种渐近方式，参见 [Pullagurla 的预印本](https://doi.org/10.5281/zenodo.25135691)。

**不等大小的原像。** 对任意有限映射，令第 $j$ 列为 $e_{f(j)}$。均匀输入下，保留概率质量 $1-\varepsilon^2$ 所需的输出个数控制了近似秩。独立重复 $N$ 次，固定 $0<\varepsilon<1$ 且 $\log(1+b_N/q_N)=o(N)$ 时，最小秩的对数除以 $N$ 收敛到输出香农熵。[Lean 极限定理](Proof/Spread/ATGRate.lean)使用自然对数。

**和量子测量的联系。** 八维泡利恒等式里的乘积分组对应七个输出，原像大小为 $3,3,3,2,2,2,1$。满足上述条件时每份约需 2.733459 比特，零误差时则为 $\log_2 7$ 比特。此处的秩针对有序数对上的线性映射，无法直接给出量子态多项式平方和的最少项数。

## 怎样复核

在项目根目录用 Python 3.11 或更高版本运行第一条命令。它只依赖标准库，校验文件哈希、核对日志并独立重算文中的有限计算。请勿开启 Python 的 `-O` 选项。

~~~bash
python3 Verification/check_all.py
~~~

若要从源码重建证明，安装 Git 和 [elan](https://github.com/leanprover/elan)。Lean 和 Mathlib 均锁定为 v4.36.0，首次获取依赖需联网。每篇论文使用独立目录。

~~~bash
cd Proof
export LEAN_NUM_THREADS=2
lake exe cache get
lake build
lake env lean Audit.lean
bash replay.sh
~~~

可直接查阅[编译日志](Verification/clean_build.log)、[17 个声明的公理依赖](Verification/clean_audit.log)和 [22 个本地模块的内核重放记录](Verification/clean_replay.log)。快速复算与完整的 Lean 验证分开进行。英文主页给出 PDF 的编译命令。

## 引用和许可

引用时请列出 *Rank bounds with a norm error and a divisible error*、项目名 `two-error-rank-bounds` 和使用的提交号或压缩包校验值。Lean、Python 和构建代码采用 [MIT](LICENSE)，稿件和源文件、原创数据及说明文字在权利允许的范围内采用 [CC BY 4.0](LICENSES/CC-BY-4.0.txt)。第三方文献和依赖沿用各自的许可。

本项目在 OpenAI Codex 协助下完成，涉及文献检索、证明、形式化、计算核验和写作。未指定个人作者或机构，也未主张发现优先权。Lean 能核验精确陈述的定理。物理解读、文献覆盖范围和创新性仍需独立审阅。
