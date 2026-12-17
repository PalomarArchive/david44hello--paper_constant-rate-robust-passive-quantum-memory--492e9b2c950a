# Good Quantum Locally Testable Codes Make Passive Memories That Survive Low-Temperature Noise and Weak Perturbations

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v2` (December 17, 2026)  
**Preprint (Zenodo):** [v1: 10.5281/zenodo.25348896](https://doi.org/10.5281/zenodo.25348896) ([latest version: 10.5281/zenodo.25348895](https://doi.org/10.5281/zenodo.25348895))  
**Lean 4 formalization (`v2`):** https://github.com/david44hello/paper_constant-rate-robust-passive-quantum-memory/tree/v2/lean

This repository contains the frozen manuscript ([`paper/constant_rate_robust_passive_quantum_memory_v2.pdf`](paper/constant_rate_robust_passive_quantum_memory_v2.pdf), `v2`), public LaTeX source ([`paper/constant_rate_robust_passive_quantum_memory.tex`](paper/constant_rate_robust_passive_quantum_memory.tex), [`paper/constant_rate_robust_passive_quantum_memory.bbl`](paper/constant_rate_robust_passive_quantum_memory.bbl), and [`paper/references.bib`](paper/references.bib)), and verified Lean 4 formalization companion (`lean/` and `comparator/`) for *Good Quantum Locally Testable Codes Make Passive Memories That Survive Low-Temperature Noise and Weak Perturbations*.

## Summary

A passive quantum memory stores quantum information in the low-energy states of a many-body Hamiltonian, with no active error correction during storage. We prove that asymptotically good quantum locally testable codes (qLTCs) give constant-rate passive quantum memories that withstand both low-temperature thermal noise and weak static perturbations of the Hamiltonian. Let H₀ = H₀⁽ⁿ⁾ be the check Hamiltonians of a family of bounded-degree binary CSS qLTCs on n qubits with k = Θ(n) logical qubits, linear distance and linear soundness (few-body Hamiltonians that are not geometrically local), and let H = H₀ + V, where V is a sum of r-body terms with ‖V‖ ≤ εn. There are constants T₀, ε₀ > 0, depending only on the distance and soundness constants, and c > 0, depending also on the locality of V and of the dynamics, with the following property. Fix a temperature 0 < T ≤ T₀, a perturbation strength ε ≤ ε₀, and polynomial rate bounds. For all n ≥ n₀ (where n₀ depends on these choices but c does not), encode k logical qubits in the unperturbed code space, evolve under the Gaussian or shifted-Metropolis quantum Gibbs sampler of Chen, Kastoryano and Gilyén built from H (with adjoint-closed local jump operators Aᵃ, Σₐ‖Aᵃ‖² ≤ 1, at any rate κ ≤ n^{c₀}), and decode with the fixed minimum-weight syndrome decoder of the unperturbed code (an ideal map; we make no efficiency claim). Then for all times t ≤ e^{cn} this procedure is e^{−cn}-close to the identity channel in diamond norm, on all k logical qubits at once. The same holds for any time-dependent, possibly non-reversible Markovian dynamics that fixes the Gibbs state of H and is built either from bounded-support terms of polynomial total strength or from Heisenberg-evolved local operators with polynomial first-moment mass; for unitary evolution under H at T = 0; and for inputs hit before storage by noise whose Kraus operators are spanned by Pauli errors of weight at most δn, with δ > 0 depending only on the code. With the explicit good qLTCs of Chen, Huang, Liu and Tang and of Gay and Granha Jeronimo, this gives unconditional constant-rate robust passive quantum memories, worst-case mixing times of at least e^{cn}, and KMS spectral gaps of at most e^{−c″n} (for any c″ < c) for the time-independent detailed-balance generators in these classes. Finally, soundness and the CSS structure can be dropped: every family of bounded-degree qubit stabilizer codes (CSS or not) with energy barrier at least bn, for a constant b > 0, stores all of its k ≥ 1 logical qubits with the same exponentially long, perturbation-robust guarantee, with code-dependent constants and a different fixed decoder. The proofs use no cluster expansions. Core storage results of this paper are formalized in Lean.

## Lean 4 Formalization

Core structural storage results of this paper (25 statements, zero custom axioms, checked with `lake comparator` using `nanoda 0.4.32`) are formalized in [`lean/`](lean/) and independently checked against [`comparator/`](comparator/). These verify the storage estimates of Theorems 1.1 and 1.2(c) for the minimum-weight decoder against every decoded test with any finite-dimensional reference system, together with Proposition 2.1, both assertions of Lemma 2.3, Lemmas 3.1 and 3.2, the abstract form of Lemma 5.1, the physical-state form of Proposition 4.1, and Lemma 4.2 for one observable (assuming Gibbs invariance of the evolution). The trace-duality and Hermitianization steps to diamond-norm bounds, the decoder as a channel, and Theorems 1.2(a), 1.2(b), 1.3, and 1.4 are not formalized. See [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md) and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv) for exact scope and verification instructions.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/constant_rate_robust_passive_quantum_memory_v2.pdf` | Frozen `v2` manuscript PDF (22 pages; MD5 `e108fc3bcd565fae8ffde2f71e7c6448`) |
| `paper/constant_rate_robust_passive_quantum_memory.tex` | Public LaTeX source for `v2` (MD5 `85708bcaf9885049b49d5fa9e88c8cd5`) |
| `paper/constant_rate_robust_passive_quantum_memory.bbl` | Compiled bibliography |
| `paper/references.bib` | BibTeX references |
| `lean/` | Lean 4 formalization companion (`PassiveMemory`, Apache License 2.0) |
| `comparator/` | Independent `lake comparator` challenge harness (Apache License 2.0) |
| `SHA256SUMS` | SHA-256 checksums for all tracked repository files |

The initial `v1` release remains preserved at tag [`v1`](https://github.com/david44hello/paper_constant-rate-robust-passive-quantum-memory/tree/v1).

## Rights

- **Manuscript (`paper/`):** Copyright (C) Dave Goel 2026–now. All rights reserved.
- **Lean 4 formalization and comparator harness (`lean/`, `comparator/`):** Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE), [`LICENSE-APACHE`](LICENSE-APACHE), and [`NOTICE`](NOTICE).
