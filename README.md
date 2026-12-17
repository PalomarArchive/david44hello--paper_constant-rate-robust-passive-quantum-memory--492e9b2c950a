# Good Quantum Locally Testable Codes Make Passive Memories That Survive Low-Temperature Noise and Weak Perturbations

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v1` (December 17, 2026)  
**Preprint (Zenodo):** [v1: 10.5281/zenodo.25348896](https://doi.org/10.5281/zenodo.25348896) ([latest version: 10.5281/zenodo.25348895](https://doi.org/10.5281/zenodo.25348895))

This repository contains the frozen manuscript ([`paper/constant_rate_robust_passive_quantum_memory_v1.pdf`](paper/constant_rate_robust_passive_quantum_memory_v1.pdf), `v1`) and public LaTeX source ([`paper/constant_rate_robust_passive_quantum_memory.tex`](paper/constant_rate_robust_passive_quantum_memory.tex), [`paper/constant_rate_robust_passive_quantum_memory.bbl`](paper/constant_rate_robust_passive_quantum_memory.bbl), and [`paper/references.bib`](paper/references.bib)) for *Good Quantum Locally Testable Codes Make Passive Memories That Survive Low-Temperature Noise and Weak Perturbations*.

## Summary

A passive quantum memory stores quantum information in the low-energy states of a many-body Hamiltonian, with no active error correction during storage. We prove that asymptotically good quantum locally testable codes (qLTCs) give constant-rate passive quantum memories that withstand both low-temperature thermal noise and weak static perturbations of the Hamiltonian. Let H₀ = H₀⁽ⁿ⁾ be the check Hamiltonians of a family of bounded-degree binary CSS qLTCs on n qubits with k = Θ(n) logical qubits, linear distance and linear soundness (few-body Hamiltonians that are not geometrically local), and let H = H₀ + V, where V is a sum of r-body terms with ‖V‖ ≤ εn. There are constants T₀, ε₀ > 0, depending only on the distance and soundness constants, and c > 0, depending also on the locality of V and of the dynamics, with the following property. Fix a temperature 0 < T ≤ T₀, a perturbation strength ε ≤ ε₀, and polynomial rate bounds. For all n ≥ n₀ (where n₀ depends on these choices but c does not), encode k logical qubits in the unperturbed code space, evolve under the Gaussian or shifted-Metropolis quantum Gibbs sampler of Chen, Kastoryano and Gilyén built from H (with adjoint-closed local jump operators Aᵃ, Σₐ‖Aᵃ‖² ≤ 1, at any rate κ ≤ n^{c₀}), and decode with the fixed minimum-weight syndrome decoder of the unperturbed code (an ideal map; we make no efficiency claim). Then for all times t ≤ e^{cn} this procedure is e^{−cn}-close to the identity channel in diamond norm, on all k logical qubits at once. The same holds for any time-dependent, possibly non-reversible Markovian dynamics that fixes the Gibbs state of H and is built either from bounded-support terms of polynomial total strength or from Heisenberg-evolved local operators with polynomial first-moment mass; for unitary evolution under H at T = 0; and for inputs hit before storage by noise whose Kraus operators are spanned by Pauli errors of weight at most δn, with δ > 0 depending only on the code. With the explicit good qLTCs of Chen, Huang, Liu and Tang and of Gay and Granha Jeronimo, this gives unconditional constant-rate robust passive quantum memories, worst-case mixing times of at least e^{cn}, and KMS spectral gaps of at most e^{−c″n} (for any c″ < c) for the time-independent detailed-balance generators in these classes. Finally, soundness and the CSS structure can be dropped: every family of bounded-degree qubit stabilizer codes (CSS or not) with energy barrier at least bn, for a constant b > 0, stores all of its k ≥ 1 logical qubits with the same exponentially long, perturbation-robust guarantee, with code-dependent constants and a different fixed decoder. The proofs use no cluster expansions.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/constant_rate_robust_passive_quantum_memory_v1.pdf` | Frozen `v1` manuscript PDF (21 pages) |
| `paper/constant_rate_robust_passive_quantum_memory.tex` | Public LaTeX source for `v1` |
| `paper/constant_rate_robust_passive_quantum_memory.bbl` | Compiled bibliography for `v1` |
| `paper/references.bib` | BibTeX references for `v1` |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, and repository metadata |

## Rights

Manuscript (`paper/`) and repository documentation: Copyright (C) Dave Goel 2026–now. All rights reserved.
