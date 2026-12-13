# Independent checks

Run `python3 Verification/check_all.py` from the repository root on Python 3.11 or later. This directory uses only the standard library. Run without `-O` so assertions are enabled. The checks do not call a numerical optimizer or require Lean.

[examples.py](examples.py) carries out three finite tests.

1. The two numerical comparisons use rational enclosures for square roots and logarithms. The output strings are checked against their full rounding intervals.
2. It tests the scaled determinant divisibility, projection inequalities and uniform rank bound on 101,250 decompositions of two-by-two matrices, with two choices of bit parameters. This is a finite regression test.
3. It constructs the multiplication tables for fields of sizes 4, 8 and 16. Direct counts of the ordered products are compared to the Kloosterman formula. It checks the entropy rates with rational intervals and checks the greedy cover against subset enumeration.

The asymptotic argument is in [ATGRate.lean](../Proof/Spread/ATGRate.lean).

## Integrity and scope

[check_all.py](check_all.py) verifies every entry in [SHA256SUMS](../SHA256SUMS) and compares the saved audit and replay to the local source inventory. The hash manifest detects changes relative to this snapshot. It does not establish authorship. Start with a fresh copy to repeat a release check after editing sources.

The default command repeats the Python computations. To repeat the formal verification as well, install the Lean dependencies in the [proof guide](../Proof/README.md) and add `--lean` for the build and axiom audit, or `--replay` for those steps and the local kernel replay.
