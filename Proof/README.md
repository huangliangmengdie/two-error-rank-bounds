# Formal proof guide

[Paper](../TwoErrorRank.pdf) · [Root module](Spread.lean) · [Axiom audit](Audit.lean) · [Toolchain](lean-toolchain) · [Dependency lockfile](lake-manifest.json)

## Reading order

Declarations are in `Spread.ATG`. Use the matrix `cast Z` for the real rank of the integer numerator. The squared Frobenius norm is `energy`. The functions `price` and `floorCost` express the denominator and numerator of the uniform rank coefficient, multiplied by the natural logarithm of two.

| Part of the paper | Main modules |
| --- | --- |
| Extracting a maximal nonzero minor and using projection | [ATGMinor](Spread/ATGMinor.lean), [ATGProject](Spread/ATGProject.lean) |
| Divisibility and a tangent inequality for the determinant | [ATGLattice](Spread/ATGLattice.lean), [ATGDet](Spread/ATGDet.lean) |
| Bounds for a single identity and for repeated blocks | [ATGBound](Spread/ATGBound.lean), [ATGBlocks](Spread/ATGBlocks.lean) |
| Unequal fibres and the uniform input distribution | [ATGFibres](Spread/ATGFibres.lean), [ATGSource](Spread/ATGSource.lean) |
| Retaining selected rows, minimum rank and finite-block estimates | [ATGKeep](Spread/ATGKeep.lean), [ATGTypical](Spread/ATGTypical.lean) |
| Convergence of normalized log rank | [ATGRate](Spread/ATGRate.lean) |
| The Pauli product map and its fibre sizes | [ATGFold](Spread/ATGFold.lean) |

`blocks` works with row and column injections and proves the logarithmic term of Theorem 1. The uniform term uses `uniform` on the same block. `fractional` constructs the fractional cover before minimization. `keep_rank` and `keep_loss` handle arbitrary retained sets, and `rank_rate` concerns the actual minimum over feasible integer matrices. The combinatorial identification of flattened shared indices, the greedy closed form of the cover and the exact endpoint arguments by reduction modulo two are explained in the manuscript.

## Build and inspect

All source paths here are relative to `Proof/`. Work in this directory with [elan](https://github.com/leanprover/elan) and Git installed. Mathlib's cache avoids compiling its dependencies locally.

~~~bash
export LEAN_NUM_THREADS=2
lake exe cache get
lake build
lake env lean Audit.lean
bash replay.sh
~~~

The [audit output](../Verification/clean_audit.log) lists the axiom dependencies of 17 selected statements. The allowed standard dependencies are `propext`, `Classical.choice` and `Quot.sound`. No project-specific axiom or proof placeholder is required. To see the type of any statement, place `import Spread` followed by a line containing `#check` and its full name in a temporary Lean file. Run `lake env lean` on that file.

[replay.sh](replay.sh) invokes Lean's `leanchecker` for each of the 22 source modules under `Spread/`, one at a time. External Mathlib modules are dependencies. The [record](../Verification/clean_replay.log) covers the local modules. For a clean local rebuild, remove only `Proof/.lake/build` from this project and repeat the commands above.
