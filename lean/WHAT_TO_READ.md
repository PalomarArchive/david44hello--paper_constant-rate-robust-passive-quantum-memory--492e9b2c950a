# What to read

This folder proves in Lean 4 the storage estimates of Theorem 1.1 and Theorem 1.2(c) on `n` qubits for the paper's minimum-weight decoder, for every reference system and every decoded test, together with the results they rest on: the decoded observable of Section 2.2, both assertions of Lemma 2.3, Lemmas 3.1 and 3.2, Proposition 4.1, Lemma 4.2 for one observable, Lemma 5.1 and Proposition 2.1. No theorem takes a result of another paper as a hypothesis. No theorem uses an axiom other than Lean's three standard axioms `propext`, `Classical.choice` and `Quot.sound`, and there are no custom axioms. [CLAIM_MAP.tsv](CLAIM_MAP.tsv) maps the claims of the paper to their theorems, or says that a claim is not formalized.

The storage theorems on qubits (`thm_1_1_qubits_ref`, `thm_1_2_c_qubits_ref`) bound `|Tr(D(ω_t - ω_0))|` for every finite-dimensional reference space `R`, every operator `A` on `(code space) ⊗ R` with `‖A‖ ≤ 1`, and the decoded observable `D = (𝒟† ⊗ id_R)(A)`. For trajectories produced by the paper's preparation and evolution channels, the paper obtains the diamond-norm bounds from these estimates by trace duality and Hermitianization. Those steps and the construction of the decoder as a channel are outside the formalization. Theorem 1.1 assumes, as the paper does, a CSS code with (Q1), (Q3) and distance at least `d₀ n`, `n ≥ n_loc` (in the form of the two inequalities it needs), a small perturbation that is a sum of local terms, a local generator with polynomial rates that annihilates traces, the temperature bound, and an initial state supported in `ran P_{λ/2}`. It takes the evolution of the physical marginal to be given by positive trace-preserving maps that fix the Gibbs state, and the master equation for `D` in integrated form; the paper deduces the invariance of the Gibbs state from `L_t(σ_β) = 0`, and that deduction is not formalized. Versions without a reference system (`thm_1_1_qubits`, `thm_1_2_c_qubits`) and in abstract operator form (`thm_1_1_abstract`, `thm_1_2_c_abstract`, for any `D` with the properties of Section 2.2 and Lemma 2.3) are also proved.

## The definitions

`Defs/Operators.lean`: operators are continuous linear maps `E →L[ℂ] E` on a finite-dimensional complex inner product space `E`, with the operator norm. Products are compositions.

- `specProj A t` is the spectral projection `1{A ≤ t}` of a self-adjoint operator `A`, by the continuous functional calculus. The paper's `P_a = 1{H₀ ≤ a n}` and `Q_a = 1{H ≤ a n}` are `specProj H₀ (a * n)` and `specProj (H₀ + V) (a * n)`.
- `tr` is the trace, `gibbsWeight β H = exp(-β H)`, and `gibbsState β H = exp(-β H) / Tr exp(-β H)`. A density operator (`IsDensity`) is positive with trace one.
- `HasBandwidth H₀ A B` says that `A` maps `ran 1{H₀ ≤ t}` into `ran 1{H₀ ≤ t + B}` for every real `t`.
- `eta λ B = λ log 2 / (2B)` and `kappa0 λ B = min(η, log 2)` are the exponents `η` and `κ₀` of the paper.

`Defs/CSS.lean`: a binary CSS code is a pair of check matrices `H_X`, `H_Z` over `𝔽₂` with `H_X H_Zᵀ = 0`. The Pauli string `X(x)Z(z)` is the pair of vectors `(x, z)`, with weight `pauliWt x z` and syndrome `(H_Z x, H_X z)`. The number of logical qubits is `k = n - rank H_X - rank H_Z`. `DistAtLeast d` says that every Pauli string that commutes with all checks and is not in the stabilizer group has weight at least `d`. `Sound s` is the condition (Q3), `NormSound` is the normalized soundness inequality, and `RowWtLe`, `IncidenceLe` are the two halves of (Q1).

`Defs/Qubits.lean`: the space of `n` qubits is `ℂ^{𝔽₂ⁿ}`. `pauli x z` maps `|y⟩` to `(-1)^{z·y} |y + x⟩`. An operator is supported on a set `S` of qubits (`SupportedOn`) when it commutes with `X_i` and `Z_i` for every qubit `i` outside `S`. `checkHam C` is the violated-check Hamiltonian `H₀ = Σ_a (I - C_a)/2` of the code `C`.

`Defs/Decoder.lean`: syndromes `(j_Z, j_X)`, the feasible syndromes, the code space projection `codeProj = 1{H₀ ≤ 0}`, a choice of minimum-weight representatives `E_j` (`MinWeightReps`, with the identity for the zero syndrome), and the decoded observable `decObs E A = Σ_j E_j A E_j†` of an operator `A` on the code space. In the paper's coordinates this is `I_syn ⊗ A`.

`Defs/DecoderRef.lean`: the same with a reference system `R`: `decObsRef E R A = Σ_j (E_j ⊗ I) A (E_j ⊗ I)†` for `A` supported on `(code space) ⊗ R`, which is `(𝒟† ⊗ id_R)(A)`. `R` is any finite-dimensional complex inner product space.

`Defs/Lindblad.lean`: the local generator `L(ρ) = -iγ[H, ρ] + Σ_μ T_μ ρ S_μ†`.

`Defs/Evolution.lean`: the Heisenberg evolution `S(t) = e^{itH} S e^{-itH}`.

## Proved

- **Proposition 2.1** (`prop_2_1_counts`, `prop_2_1_sound`, `prop_2_1_sound_rate`): under (Q1), (Q2), distance at least 2 and no zero rows, `min(m_X, m_Z) ≥ R₀ n / w` and `m_X + m_Z ≤ Δ n`; the normalized soundness inequality implies (Q3) with `s = ρ c_m`, and with `s = ρ R₀ / w`.
- **Section 2.2** (`sec_2_2_reps_exist`, `sec_2_2_decoded_obs`, `sec_2_2_decoded_obs_ref`): minimum-weight representatives exist, and for `A` on the code space (with or without `R`) with `‖A‖ ≤ 1` the decoded observable has norm at most 1 and commutes with `H₀`.
- **Lemma 2.3, second assertion** (`lemma_2_3_commutator`, `lemma_2_3_commutator_ref`): under (Q1), (Q3), distance at least `d₀ n` and `n > 10(rΔ/s + r)/d₀`, `[D, T] P_h = 0` for every operator `T` on at most `r` qubits, with `h = s d₀/5`.
- **Lemma 2.3, first assertion** (`lemma_2_3_bandwidth`): on `n` qubits, an operator `T` supported on a set `S` of qubits, and its adjoint, have bandwidth `B` with respect to the check Hamiltonian for every `B ≥ |S| Δ`, where every qubit lies in at most `Δ` checks.
- **Lemma 3.1** (`lemma_3_1`): if `A₁ ≥ u` and `A₂ ≤ v` with `u > v`, then `A₁X - XA₂ = Y` has exactly one solution, and `‖X‖ ≤ ‖Y‖/(u - v)`.
- **Lemma 3.2** (`lemma_3_2`): for self-adjoint `H₀` and `V`, `V` of bandwidth `B > 0`, `‖V‖ ≤ εn` and `ε ≤ λ/4`, both window overlaps are at most `e^{-ηn}` whenever `b - a ≥ λ`, for every `n ≥ 1`. On qubits (`lemma_3_2_qubits`) this gives both physical overlap bounds of the lemma as printed: `H₀` is the check Hamiltonian, `V` is a sum of terms on at most `r` qubits, and `B = max(1, rΔ)`. The last sentence of the lemma, tensoring with `I_R`, is `lemma_3_2_reference`.
- **Proposition 4.1** (`prop_4_1`): for a positive trace-preserving map `Φ` that fixes the Gibbs state with `β ≥ 2 log 2/λ`, and a density operator `ρ₀` supported in `ran P_{λ/2}`, `Tr((I - Q_{5λ/2}) Φ(ρ₀)) ≤ 2e^{-ηn} + e^{(log 2 - βλ)n} ≤ 3e^{-κ₀n}`, where `dim E ≤ 2ⁿ`. This is the physical state; the storage theorems with a reference system use it through the physical marginal.
- **Lemma 4.2, the estimate for one observable** (`lemma_4_2_observable`): if `Tr(Dρ_t) - Tr(Dρ_0) = ∫₀ᵗ Tr(M_s ρ_s) ds` with `‖M_s‖ ≤ p` and `‖M_s Q‖ ≤ p e^{-κ₀n/2}`, the states are confined as in Proposition 4.1, and `(1 + √3)p ≤ e^{κ₀n/4}`, then `|Tr(D(ρ_t - ρ_0))| ≤ e^{-cn}` for `0 ≤ t ≤ e^{cn}`, `c = κ₀/8`.
- **Theorem 1.1 on qubits** (`thm_1_1_qubits_ref`, and `thm_1_1_qubits` without `R`): `|Tr(D(ω_t - ω_0))| ≤ e^{-cn}` for `0 ≤ t ≤ e^{cn}`, with `λ = s d₀/80`, `B = max(1, rΔ)` and `c = κ₀/8`, whenever `(1 + √3) · 2K₀ n^{α₀}(1 + λn/4) ≤ e^{κ₀n/4}`; this size condition holds for all large `n` (`thm_1_1_n0`).
- **Theorem 1.2(c) on qubits** (`thm_1_2_c_qubits_ref`, and `thm_1_2_c_qubits` without `R`): `|Tr(D((e^{-itH} ⊗ I)ω₀(e^{itH} ⊗ I) - ω₀))| ≤ (4 + 2εn)e^{-ηn/2}` for `|t| ≤ e^{ηn/2}`.
- **Theorem 1.1, abstract form** (`thm_1_1_abstract`): for a local generator with polynomial rates that annihilates traces, positive trace-preserving evolution maps that fix the Gibbs state, and any `D` as above, `|Tr(D(ρ_t - ρ_0))| ≤ e^{-cn}` for `0 ≤ t ≤ e^{cn}`. The threshold `n₀` exists (`thm_1_1_n0`).
- **Theorem 1.2(c), abstract form** (`thm_1_2_c_abstract`): for the unitary evolution `e^{-itH} ρ₀ e^{itH}` and any `D` as above, `|Tr(D(ρ_t - ρ_0))| ≤ (4 + 2εn)e^{-ηn/2}` for `|t| ≤ e^{ηn/2}`.
- **Lemma 5.1** (`lemma_5_1_a`, `lemma_5_1_b`, `lemma_5_1_c`), abstract form: the window and commutator bounds for Heisenberg-evolved operators of bandwidth `B ≤ λn`.

## Not formalized

The decoder as a channel and the syndrome coordinates `U` of Section 2.2 (the decoded observable is written directly as a sum over syndromes); the trace duality and Hermitianization steps that give the trace-norm and diamond-norm bounds in Lemma 4.2 and Theorems 1.1 and 1.2; the deduction of Gibbs invariance of the evolution from `L_t(σ_β) = 0`; the noisy-preparation clause of Theorem 1.1; Proposition 5.2 and Theorem 1.2(a); Lemma 5.3, Corollary 5.4, Propositions 5.5 and 5.6 and Theorem 1.2(b), which rest on the quantum Gibbs samplers of Chen, Kastoryano and Gilyén; Theorem 1.3, which uses the code families of Chen, Huang, Liu and Tang and of Gay and Granha Jeronimo; and Section 7 with Theorem 1.4.

## Where a Lean proof takes another route

- **Lemma 2.3, first assertion.** Lean splits the checks into those that touch the support of `T` and those that do not. The second kind commute with `T`; the first kind add at most `|S| Δ` to the energy. A comparison of the two spectral cuts then gives the bandwidth, without expanding `T` in Pauli strings.
- **Proposition 4.1.** In place of trace-norm contractivity, Lean bounds `ρ₀` by the operator inequality `(A + B)ρ(A + B)* ≤ (1 + t) AρA* + (1 + 1/t) BρB*` with `t = e^{-ηn}`, and uses only that `Φ` is positive, preserves the trace and fixes the Gibbs state; the constants are the same.
- **Lemma 2.3, second assertion.** Lean expands a local operator in Pauli strings supported on its support (the strings are orthogonal for the trace), shows that the Pauli translates of one codeword span the whole space, so that the syndrome sectors resolve the identity with exact energies, and then shows as in the paper that each transition between corrections is a scalar on the code space.
- **Lemma 3.1.** The paper writes the solution as an integral. Lean applies the equation to a vector where `X` attains its norm and uses the adjoint; injectivity then gives a solution in finite dimension.
- **Lemma 4.2.** Lean expands the trace in an eigenbasis of `ρ` and replaces the Cauchy–Schwarz step by the inequality `x ≤ a/2 + x²/(2a)`, with the same constant `√3`.
- **Theorem 1.2(c).** Instead of differentiating `Tr(D σ_t)`, Lean bounds the drift of the compressed observable `Q'DQ'` directly; the constants are the same.
- **Lemma 5.1(b).** Duhamel's identity is replaced by the mean-value inequality for the operator path `s ↦ e^{-isH} D e^{isH}`.

## Comparing the statements

[RegistryChallenge.lean](RegistryChallenge.lean) states `PassiveMemoryTarget.passive_quantum_memory_theorems` using only Mathlib imports and zero custom definitions (`definition_names: []`), with one intentional placeholder; [RegistrySolution.lean](RegistrySolution.lean) proves it from `PassiveMemory`. See [comparator.json](comparator.json) and [README.md](README.md).

## How this release was checked

We built the project from a clean checkout with Lean 4.35.0 and the pinned Mathlib release. For all 25 theorems, `#print axioms` reported only `propext`, `Classical.choice` and `Quot.sound`.

`leanchecker` replayed the compiled library. All seven checks of the full declaration export passed, using Lean's default and paranoid kernels, Lean4Lean, con-leche, con-ron, the bundled NanoDa and NanoDa 0.4.32. Both NanoDa runs reported a printing error for the axiom list and no type-checking errors. We verified the axiom list directly in Lean and in the export.

`lake comparator` accepted all 25 statements in standard and `--paranoid` modes with NanoDa 0.4.32. The second run used the same challenge and solution exports as the first. Comparator checks the proofs against the Lean statements. We checked the statements and definitions separately against the paper.
