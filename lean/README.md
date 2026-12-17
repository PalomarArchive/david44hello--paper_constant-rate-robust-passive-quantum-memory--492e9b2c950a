# Lean proofs: passive quantum memories from good quantum locally testable codes

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_constant-rate-robust-passive-quantum-memory).

Lean 4 proves, with no hypothesis taken from another paper:

- **Theorem 1.1** and **Theorem 1.2(c)**, the storage estimates, on `n` qubits for the paper's minimum-weight decoder: for every finite-dimensional reference system `R` and every decoded test `A` on `(code space) ⊗ R` with `‖A‖ ≤ 1`, the decoded expectation changes by at most `e^{-cn}` up to time `e^{cn}` (thermal, Theorem 1.1) and by at most `(4 + 2εn)e^{-ηn/2}` for `|t| ≤ e^{ηn/2}` (unitary, Theorem 1.2(c)). The diamond-norm bounds and the decoder as a channel are not formalized, and Theorem 1.1 assumes the invariance of the Gibbs state under the evolution.
- **Lemma 2.3**, both assertions, the decoded observable of **Section 2.2**, **Lemmas 3.1 and 3.2**, the physical-state form of **Proposition 4.1**, the one-observable estimate of **Lemma 4.2**, the abstract form of **Lemma 5.1**, and **Proposition 2.1**.

What is proved, what is outside the formalization, and the definitions: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 25 distinct declarations across 25 mapped rows (11 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
