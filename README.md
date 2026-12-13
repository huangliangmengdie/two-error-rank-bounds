# Rank bounds with a norm error and a divisible error

[Paper · PDF](TwoErrorRank.pdf) · [LaTeX](Manuscript/paper.tex) · [Lean guide](Proof/README.md) · [Independent checks](Verification/README.md) · [中文说明](README.zh-CN.md)

**Research preprint • 13 December 2026 • Not peer reviewed**

Let $Y=2^{-b}Z+2^qG+E$ with $Z,G$ integral, $b\ge0$, $q\ge1$ integers, and $\|E\|_F\le\varepsilon\|Y\|_F$ for $0\le\varepsilon<1$. The quantity to minimize is the real rank of $Z$.

**An identity block loses dimensions before the remaining error is spent.** Projecting onto the surviving column space makes that fact quantitative. For a shared-index flattening of rank $r$ we obtain

$$\operatorname{rank} Z\ \ge\ \frac{(1-\varepsilon^2)r}{q+b}\max\left\{q-\log_2(1+\varepsilon),\,q-1+\frac{1}{4\ln 2}\right\}.$$

The first term strengthens the real-valued right side of [Theorem 2.1 in the specified version of *Arithmetic tensor geometry*](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf) for positive error and nonzero rank. For related exact windows and a different asymptotic regime see [Pullagurla (2026)](https://doi.org/10.5281/zenodo.25135691).

## Unequal fibres

For an incidence matrix with columns $e_{f(j)}$, rank is controlled by the least fractional number of output symbols covering probability $1-\varepsilon^2$ under uniform input. For $N$ independent copies, fixed $0<\varepsilon<1$ and $\log(1+b_N/q_N)=o(N)$, the logarithm of the least feasible rank divided by $N$ converges to the output Shannon entropy.

[ATGRate.lean](Proof/Spread/ATGRate.lean) proves this limit in natural units. For the field-product map of the eight-dimensional Pauli measurement identity, the result is approximately **2.733459 bits** per copy. At zero error the rate is $\log_2 7$ bits. This concerns a linear map on all ordered pairs, without a restriction to arrays attained by quantum states.

## Reproduce the results

Run the commands below from the project root. The first uses Python 3.11 or later and only the standard library. It checks the release hashes, checks consistency of the saved logs and runs the independent computations. Run without Python's optimization flag.

~~~bash
python3 Verification/check_all.py
~~~

For a new formal verification, install [elan](https://github.com/leanprover/elan) and Git. The first download requires internet access. Lean and Mathlib are pinned to v4.36.0. Use a separate project directory for each paper.

~~~bash
cd Proof
export LEAN_NUM_THREADS=2
lake exe cache get
lake build
lake env lean Audit.lean
bash replay.sh
~~~

The release includes a [build log](Verification/clean_build.log), an [audit of 17 declarations](Verification/clean_audit.log) and a [kernel replay log for 22 local modules](Verification/clean_replay.log). The proof does not call the verification scripts.

To build the PDF from the root, use TeX Live with mathpazo, microtype and the usual AMS packages.

~~~bash
mkdir -p build
for pass in 1 2 3; do
  pdflatex -halt-on-error -output-directory=build Manuscript/paper.tex
done
~~~

## Attribution and reuse

This is an AI-assisted preprint, released for independent review. OpenAI Codex assisted with literature searches, proof development, writing, formalization and verification scripts. No individual authorship or institutional affiliation is asserted. A Lean check applies to the stated formal theorems. The interpretation of the statements, exposition and assessment of prior work remain open to scrutiny.

Please cite *Rank Bounds with a Norm Error and a Divisible Error* and identify the version of `two-error-rank-bounds` by its repository commit or archive checksum. Code, including Lean, Python and build configuration, is under the [MIT License](LICENSE). Manuscripts, their sources and figures, original research data and prose are under [CC BY 4.0](LICENSES/CC-BY-4.0.txt) to the extent rights are held by the contributors. Credit the project by title and link to the source. Third-party works and dependencies retain their own terms.
