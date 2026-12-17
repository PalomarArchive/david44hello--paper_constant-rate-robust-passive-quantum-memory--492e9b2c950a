-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PassiveMemory.Defs.Operators
public import PassiveMemory.Defs.CSS
public import PassiveMemory.Defs.Lindblad
public import PassiveMemory.Defs.Qubits
public import PassiveMemory.Defs.Evolution
public import PassiveMemory.Defs.Decoder
public import PassiveMemory.Defs.DecoderRef
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import PassiveMemory.Proofs.Css
public import PassiveMemory.Proofs.QubitStorage
public import PassiveMemory.Proofs.QubitBand
public import PassiveMemory.Proofs.Confinement
public import PassiveMemory.Proofs.Storage
public import PassiveMemory.Proofs.Unitary
public import PassiveMemory.Proofs.Threshold
public import PassiveMemory.Proofs.Transfer
public import PassiveMemory.Proofs.Windows
public import PassiveMemory.Proofs.Reference
public import PassiveMemory.Proofs.Evolved
public import PassiveMemory.Proofs.DecoderCommutator
public import PassiveMemory.Proofs.DecoderObs
public import PassiveMemory.Proofs.DecoderReference
public import PassiveMemory.Proofs.QubitReference

/-!
# The formalized results

Each theorem states one result of the paper, named by its number there. Operators act on a
finite-dimensional complex Hilbert space `E`; the paper's `E` is `(ℂ²)^{⊗ n}`, and every operator
result below holds for every such space, with `dim E ≤ 2ⁿ` assumed where the paper uses `dim = 2ⁿ`.
-/

@[expose] public section

namespace PassiveMemory

open scoped InnerProductSpace
open scoped TensorProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E]

/-- **Proposition 2.1**, counts: under (Q1)–(Q2), `d ≥ 2` and no zero rows,
`min(m_X, m_Z) ≥ R₀ n / w` and `m_X + m_Z ≤ Δ n`. -/
theorem prop_2_1_counts {n mX mZ : ℕ} (C : CSSCode n mX mZ) (w Δ : ℕ) (R₀ : ℝ) (hw : 0 < w)
    (hrow : C.RowWtLe w) (hinc : C.IncidenceLe Δ) (hk : R₀ * n ≤ C.k) (hd : C.DistAtLeast 2)
    (hz : C.NoZeroRows) :
    R₀ * n / w ≤ mX ∧ R₀ * n / w ≤ mZ ∧ mX + mZ ≤ Δ * n :=
  prop_2_1_counts_proof C w Δ R₀ hw hrow hinc hk hd hz

/-- **Proposition 2.1**, soundness, general form: if `min(m_X, m_Z) ≥ c_m n` and both check matrices
satisfy the normalized soundness inequality with constant `ρ`, then (Q3) holds with `s = ρ c_m`. -/
theorem prop_2_1_sound {n mX mZ : ℕ} (C : CSSCode n mX mZ) (ρ cm : ℝ) (hρ : 0 < ρ) (hcm : 0 < cm)
    (hn : 0 < n) (hmX : cm * n ≤ mX) (hmZ : cm * n ≤ mZ) (hX : NormSound C.HX ρ)
    (hZ : NormSound C.HZ ρ) :
    C.Sound (ρ * cm) :=
  prop_2_1_sound_proof C ρ cm hρ hcm hn hmX hmZ hX hZ

/-- **Proposition 2.1**, soundness: under (Q1)–(Q2), `d ≥ 2`, no zero rows and the normalized
soundness inequality for both check matrices, (Q3) holds with `s = ρ R₀ / w`. -/
theorem prop_2_1_sound_rate {n mX mZ : ℕ} (C : CSSCode n mX mZ) (w Δ : ℕ) (R₀ ρ : ℝ) (hw : 0 < w)
    (hR₀ : 0 < R₀) (hρ : 0 < ρ) (hn : 0 < n) (hrow : C.RowWtLe w) (hinc : C.IncidenceLe Δ)
    (hk : R₀ * n ≤ C.k) (hd : C.DistAtLeast 2) (hz : C.NoZeroRows) (hX : NormSound C.HX ρ)
    (hZ : NormSound C.HZ ρ) :
    C.Sound (ρ * R₀ / w) :=
  prop_2_1_sound_rate_proof C w Δ R₀ ρ hw hR₀ hρ hn hrow hinc hk hd hz hX hZ

/-- **Lemma 2.3**, first assertion (bandwidth), on `n` qubits: if every qubit lies in at most `Δ`
checks of the CSS code, then every operator `T` supported on a set `S` of qubits has no matrix
elements between eigenspaces of the check Hamiltonian `H₀` whose energies differ by more than any
`B ≥ |S| Δ`: `T` and `T†` map `ran 1{H₀ ≤ t}` into `ran 1{H₀ ≤ t + B}` for every `t`. -/
theorem lemma_2_3_bandwidth {n mX mZ : ℕ} (C : CSSCode n mX mZ) (Δ : ℕ) (hinc : C.IncidenceLe Δ)
    (S : Finset (Fin n)) (T : Qubits n →L[ℂ] Qubits n) (hT : SupportedOn T S) (B : ℝ)
    (hB : (S.card : ℝ) * Δ ≤ B) :
    HasBandwidth (checkHam C) T B ∧ HasBandwidth (checkHam C) (star T) B :=
  lemma_2_3_bandwidth_proof C Δ hinc S T hT B hB

/-- **Lemma 3.2** on `n` qubits, as printed: for the check Hamiltonian `H₀` of a CSS code with
combined qubit incidence at most `Δ`, a perturbation `V = Σ_j v_j` with each `v_j` supported on at
most `r` qubits, `V = V†`, `‖V‖ ≤ ε n`, `ε ≤ λ/4`, and `B = max(1, r Δ)`: for all `n ≥ 1` and
`b - a ≥ λ`, both overlaps `‖(I - P_b) Q_a‖` and `‖(I - Q_b) P_a‖` are at most `e^{-η n}`. -/
theorem lemma_3_2_qubits {n mX mZ : ℕ} (C : CSSCode n mX mZ) (Δ r : ℕ) (hinc : C.IncidenceLe Δ)
    {ι : Type*} [Fintype ι] (v : ι → Qubits n →L[ℂ] Qubits n) (S : ι → Finset (Fin n))
    (hv : ∀ j, SupportedOn (v j) (S j) ∧ (S j).card ≤ r) (hV : IsSelfAdjoint (∑ j, v j))
    (hn : 1 ≤ n) (lam ε : ℝ) (hlam : 0 < lam) (hVn : ‖∑ j, v j‖ ≤ ε * n) (hε : ε ≤ lam / 4)
    (a b : ℝ) (hab : lam ≤ b - a) :
    ‖(1 - specProj (checkHam C) (b * n)) * specProj (checkHam C + ∑ j, v j) (a * n)‖ ≤
        Real.exp (-(eta lam (max 1 ((r : ℝ) * Δ))) * n) ∧
      ‖(1 - specProj (checkHam C + ∑ j, v j) (b * n)) * specProj (checkHam C) (a * n)‖ ≤
        Real.exp (-(eta lam (max 1 ((r : ℝ) * Δ))) * n) :=
  lemma_3_2_qubits_of C Δ r hinc v S hv hV hn lam ε hlam hVn hε a b hab (@lemma_3_2_proof (Qubits n) _ _ _ _)

/-- **Lemma 3.1** (rectangular Sylvester bound): if `A₁ ≥ u` and `A₂ ≤ v` are self-adjoint with
`u > v`, then `A₁ X - X A₂ = Y` has exactly one solution `X`, and `‖X‖ ≤ ‖Y‖ / (u - v)`. -/
theorem lemma_3_1 {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    [CompleteSpace F]
    (A₁ : E →L[ℂ] E) (A₂ : F →L[ℂ] F) (h₁ : IsSelfAdjoint A₁) (h₂ : IsSelfAdjoint A₂) (u v : ℝ)
    (huv : v < u) (hu : ∀ x : E, u * ‖x‖ ^ 2 ≤ RCLike.re ⟪A₁ x, x⟫_ℂ)
    (hv : ∀ y : F, RCLike.re ⟪A₂ y, y⟫_ℂ ≤ v * ‖y‖ ^ 2) (Y : F →L[ℂ] E) :
    (∃! X : F →L[ℂ] E, A₁ ∘L X - X ∘L A₂ = Y) ∧
      ∀ X : F →L[ℂ] E, A₁ ∘L X - X ∘L A₂ = Y → ‖X‖ ≤ ‖Y‖ / (u - v) :=
  lemma_3_1_proof A₁ A₂ h₁ h₂ u v huv hu hv Y

/-- **Lemma 3.2** (spectral-window comparison): let `H₀`, `V` be self-adjoint, `V` of `H₀`-bandwidth
`B > 0`, `‖V‖ ≤ ε n` with `ε ≤ λ / 4`. Then for all `n ≥ 1` and `b - a ≥ λ`, both overlaps
`‖(I - P_b) Q_a‖` and `‖(I - Q_b) P_a‖` are at most `e^{-η n}`, `η = λ log 2 / (2B)`, where
`P_a = 1{H₀ ≤ a n}` and `Q_a = 1{H₀ + V ≤ a n}`. -/
theorem lemma_3_2 (H₀ V : E →L[ℂ] E) (hH₀ : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V) (n : ℕ)
    (hn : 1 ≤ n) (B lam ε : ℝ) (hB : 0 < B) (hlam : 0 < lam) (hVn : ‖V‖ ≤ ε * n)
    (hε : ε ≤ lam / 4) (hband : HasBandwidth H₀ V B) (a b : ℝ) (hab : lam ≤ b - a) :
    ‖(1 - specProj H₀ (b * n)) * specProj (H₀ + V) (a * n)‖ ≤ Real.exp (-(eta lam B) * n) ∧
      ‖(1 - specProj (H₀ + V) (b * n)) * specProj H₀ (a * n)‖ ≤ Real.exp (-(eta lam B) * n) :=
  lemma_3_2_proof H₀ V hH₀ hV n hn B lam ε hB hlam hVn hε hband a b hab

/-- **Lemma 3.2**, last sentence: the estimate is unchanged upon tensoring with `I_R` for any
reference space `R`: both overlaps of the operators `P ⊗ I_R`, `Q ⊗ I_R` are at most `e^{-η n}`. -/
theorem lemma_3_2_reference (R : Type*) [NormedAddCommGroup R] [InnerProductSpace ℂ R]
    (H₀ V : E →L[ℂ] E) (hH₀ : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V) (n : ℕ)
    (hn : 1 ≤ n) (B lam ε : ℝ) (hB : 0 < B) (hlam : 0 < lam) (hVn : ‖V‖ ≤ ε * n)
    (hε : ε ≤ lam / 4) (hband : HasBandwidth H₀ V B) (a b : ℝ) (hab : lam ≤ b - a) :
    ‖(1 - (specProj H₀ (b * n)).rTensor R) * (specProj (H₀ + V) (a * n)).rTensor R‖ ≤
      Real.exp (-(eta lam B) * n) ∧
    ‖(1 - (specProj (H₀ + V) (b * n)).rTensor R) * (specProj H₀ (a * n)).rTensor R‖ ≤
      Real.exp (-(eta lam B) * n) :=
  lemma_3_2_reference_proof R H₀ V hH₀ hV n hn B lam ε hB hlam hVn hε hband a b hab

/-- **Proposition 4.1** (time-uniform energy confinement), for the physical state: let `Φ` be a
positive, trace-preserving linear map fixing the Gibbs state `σ_β(H₀ + V)` with `β ≥ 2 log 2 / λ`,
and `ρ₀` a density operator supported in `ran P_{λ/2}`. Under the hypotheses of Lemma 3.2 and
`dim E ≤ 2ⁿ`, with `Q = Q_{5λ/2}`, the number `Tr((I - Q) Φ(ρ₀))` is real and
`Tr((I - Q) Φ(ρ₀)) ≤ 2 e^{-η n} + e^{(log 2 - β λ) n} ≤ 3 e^{-κ₀ n}`. -/
theorem prop_4_1 (H₀ V : E →L[ℂ] E) (hH₀ : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V) (n : ℕ)
    (hn : 1 ≤ n) (B lam ε β : ℝ) (hB : 0 < B) (hlam : 0 < lam) (hVn : ‖V‖ ≤ ε * n)
    (hε : ε ≤ lam / 4) (hband : HasBandwidth H₀ V B) (hdim : Module.finrank ℂ E ≤ 2 ^ n)
    (hβ : 2 * Real.log 2 / lam ≤ β) (Φ : (E →L[ℂ] E) →ₗ[ℂ] (E →L[ℂ] E))
    (hΦpos : ∀ A : E →L[ℂ] E, A.IsPositive → (Φ A).IsPositive)
    (hΦtr : ∀ A : E →L[ℂ] E, tr (Φ A) = tr A)
    (hΦgibbs : Φ (gibbsState β (H₀ + V)) = gibbsState β (H₀ + V)) (ρ₀ : E →L[ℂ] E)
    (hρ₀ : IsDensity ρ₀)
    (hsupp : specProj H₀ (lam / 2 * n) * ρ₀ * specProj H₀ (lam / 2 * n) = ρ₀) :
    (tr ((1 - specProj (H₀ + V) (5 * lam / 2 * n)) * Φ ρ₀)).im = 0 ∧
      (tr ((1 - specProj (H₀ + V) (5 * lam / 2 * n)) * Φ ρ₀)).re ≤
        2 * Real.exp (-(eta lam B) * n) + Real.exp ((Real.log 2 - β * lam) * n) ∧
      2 * Real.exp (-(eta lam B) * n) + Real.exp ((Real.log 2 - β * lam) * n) ≤
        3 * Real.exp (-(kappa0 lam B) * n) :=
  prop_4_1_of_window H₀ V hH₀ hV n hn B lam ε β hlam hdim hβ Φ hΦpos hΦtr hΦgibbs ρ₀ hρ₀ hsupp
    (lemma_3_2 H₀ V hH₀ hV n hn B lam ε hB hlam hVn hε hband (lam / 2) (3 * lam / 2)
      (by linarith)).2

/-- **Lemma 4.2**, the decoded-observable estimate behind (4.3): let `ρ_t` (`t ≥ 0`) be density
operators with `Tr(D ρ_t) - Tr(D ρ_0) = ∫₀ᵗ Tr(M_s ρ_s) ds` (an absolutely continuous evolution with
`d/dt Tr(D ρ_t) = Tr(M_t ρ_t)`), confined as in Proposition 4.1 (`Tr((I - Q) ρ_t) ≤ 3 e^{-κ₀ n}`),
with `‖M_t‖ ≤ p` and `‖M_t Q‖ ≤ p e^{-κ₀ n / 2}` for almost every `t ≥ 0`. If
`(1 + √3) p ≤ e^{κ₀ n / 4}`, then `|Tr(D (ρ_t - ρ_0))| ≤ e^{-c n}` for `0 ≤ t ≤ e^{c n}`,
`c = κ₀ / 8`. -/
theorem lemma_4_2_observable (Q D : E →L[ℂ] E) (hQ : IsSelfAdjoint Q) (hQQ : Q * Q = Q)
    (ρ M : ℝ → E →L[ℂ] E) (n : ℕ) (κ₀ p : ℝ) (hκ₀ : 0 < κ₀) (hp : 0 < p)
    (hρ : ∀ t, 0 ≤ t → IsDensity (ρ t))
    (hconf : ∀ t, 0 ≤ t → (tr ((1 - Q) * ρ t)).re ≤ 3 * Real.exp (-κ₀ * n))
    (hM : ∀ᵐ t ∂MeasureTheory.volume, 0 ≤ t →
      ‖M t‖ ≤ p ∧ ‖M t * Q‖ ≤ p * Real.exp (-κ₀ * n / 2))
    (hint : ∀ t, 0 ≤ t → IntervalIntegrable (fun s => tr (M s * ρ s)) MeasureTheory.volume 0 t)
    (hFTC : ∀ t, 0 ≤ t → tr (D * ρ t) - tr (D * ρ 0) = ∫ s in (0 : ℝ)..t, tr (M s * ρ s))
    (hsize : (1 + Real.sqrt 3) * p ≤ Real.exp (κ₀ * n / 4)) (t : ℝ) (ht₀ : 0 ≤ t)
    (ht : t ≤ Real.exp (κ₀ / 8 * n)) :
    ‖tr (D * (ρ t - ρ 0))‖ ≤ Real.exp (-(κ₀ / 8) * n) :=
  lemma_4_2_observable_proof Q D hQ hQQ ρ M n κ₀ p hκ₀ hp hρ hconf hM hint hFTC hsize t ht₀ ht

/-- **Theorem 1.1**, the storage estimate in abstract operator form (no reference system). Let `H₀`,
`V` be as in Lemma 3.2 with `dim E ≤ 2ⁿ`, `β ≥ 2 log 2 / λ`, and let `D` be any operator with
`‖D‖ ≤ 1`, `[H₀, D] = 0` and `[D, T] P_h = 0` (`h = 16 λ`) for `T = V` and for every local operator
`T_μ(s)` of a local Lindblad generator `L_s(ρ) = -i γ(s) [H, ρ] + Σ_μ T_μ(s) ρ S_μ(s)†` that
annihilates traces (`Σ_μ S_μ† T_μ = 0`) and has polynomial rate (`|γ(s)| ≤ K₀ n^{α₀}`,
`Σ_μ ‖T_μ(s)‖ ‖S_μ(s)‖ ≤ K₀ n^{α₀}` for a.e. `s ≥ 0`). Let `Φ_t` (`t ≥ 0`) be positive,
trace-preserving maps fixing the Gibbs state of `H = H₀ + V`, and `ρ₀` a density operator supported
in `ran P_{λ/2}` whose evolution `ρ_t = Φ_t(ρ₀)` obeys the master equation for `D`:
`Tr(D ρ_t) - Tr(D ρ₀) = ∫₀ᵗ Tr(D L_s(ρ_s)) ds`. If `(1 + √3) p ≤ e^{κ₀ n / 4}` with
`p = 2 K₀ n^{α₀} (1 + (λ/4) n)`, then `|Tr(D (ρ_t - ρ₀))| ≤ e^{-c n}` for `0 ≤ t ≤ e^{c n}`,
`c = κ₀ / 8`. (In the paper `D` is the Heisenberg-picture decoded observable, whose properties are
Lemma 2.3.) -/
theorem thm_1_1_abstract (H₀ V D : E →L[ℂ] E) (hH₀ : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V)
    (n : ℕ) (hn : 1 ≤ n) (B lam ε β K₀ α₀ : ℝ) (hB : 0 < B) (hlam : 0 < lam) (hK₀ : 0 < K₀)
    (hVn : ‖V‖ ≤ ε * n) (hε : ε ≤ lam / 4) (hband : HasBandwidth H₀ V B)
    (hdim : Module.finrank ℂ E ≤ 2 ^ n) (hβ : 2 * Real.log 2 / lam ≤ β)
    (hD : ‖D‖ ≤ 1) (hDH₀ : D * H₀ = H₀ * D)
    (hDV : (D * V - V * D) * specProj H₀ (16 * lam * n) = 0)
    {ι : Type*} [Fintype ι] (γ : ℝ → ℝ) (T S : ℝ → ι → E →L[ℂ] E)
    (hDT : ∀ s μ, (D * T s μ - T s μ * D) * specProj H₀ (16 * lam * n) = 0)
    (htrace : ∀ s, ∑ μ, star (S s μ) * T s μ = 0)
    (hrate : ∀ᵐ s ∂MeasureTheory.volume, 0 ≤ s →
      |γ s| ≤ K₀ * n ^ α₀ ∧ ∑ μ, ‖T s μ‖ * ‖S s μ‖ ≤ K₀ * n ^ α₀)
    (Φ : ℝ → (E →L[ℂ] E) →ₗ[ℂ] (E →L[ℂ] E))
    (hΦpos : ∀ t, 0 ≤ t → ∀ A : E →L[ℂ] E, A.IsPositive → (Φ t A).IsPositive)
    (hΦtr : ∀ t, 0 ≤ t → ∀ A : E →L[ℂ] E, tr (Φ t A) = tr A)
    (hΦgibbs : ∀ t, 0 ≤ t → Φ t (gibbsState β (H₀ + V)) = gibbsState β (H₀ + V))
    (ρ₀ : E →L[ℂ] E) (hρ₀ : IsDensity ρ₀)
    (hsupp : specProj H₀ (lam / 2 * n) * ρ₀ * specProj H₀ (lam / 2 * n) = ρ₀)
    (hint : ∀ t, 0 ≤ t → IntervalIntegrable
      (fun s => tr (D * lindbladLocal (γ s) (H₀ + V) (T s) (S s) (Φ s ρ₀))) MeasureTheory.volume 0 t)
    (hmaster : ∀ t, 0 ≤ t → tr (D * Φ t ρ₀) - tr (D * ρ₀) =
      ∫ s in (0 : ℝ)..t, tr (D * lindbladLocal (γ s) (H₀ + V) (T s) (S s) (Φ s ρ₀)))
    (hsize : (1 + Real.sqrt 3) * (2 * K₀ * n ^ α₀ * (1 + lam / 4 * n)) ≤
      Real.exp (kappa0 lam B * n / 4))
    (t : ℝ) (ht₀ : 0 ≤ t) (ht : t ≤ Real.exp (kappa0 lam B / 8 * n)) :
    ‖tr (D * (Φ t ρ₀ - ρ₀))‖ ≤ Real.exp (-(kappa0 lam B / 8) * n) :=
  thm_1_1_abstract_of H₀ V D hH₀ hV n hn B lam ε β K₀ α₀ hB hlam hK₀ hVn hε hband hdim hβ hD hDH₀
    hDV γ T S hDT htrace hrate Φ hΦpos hΦtr hΦgibbs ρ₀ hρ₀ hsupp hint hmaster hsize
    (lemma_3_2 H₀ V hH₀ hV n hn B lam ε hB hlam hVn hε hband (5 * lam / 2) (16 * lam)
      (by linarith)).1
    (fun s hs => (prop_4_1 H₀ V hH₀ hV n hn B lam ε β hB hlam hVn hε hband hdim hβ (Φ s) (hΦpos s hs)
        (hΦtr s hs) (hΦgibbs s hs) ρ₀ hρ₀ hsupp).2.1.trans
      (prop_4_1 H₀ V hH₀ hV n hn B lam ε β hB hlam hVn hε hband hdim hβ (Φ s) (hΦpos s hs)
        (hΦtr s hs) (hΦgibbs s hs) ρ₀ hρ₀ hsupp).2.2)
    (fun Q D hQ hQQ ρ M n κ₀ p hκ₀ hp hρ hconf hM hint hFTC hsize t ht₀ ht =>
      lemma_4_2_observable Q D hQ hQQ ρ M n κ₀ p hκ₀ hp hρ hconf hM hint hFTC hsize t ht₀ ht)
    t ht₀ ht

/-- **Theorem 1.2(c)**, zero-temperature closed-system storage in abstract operator form (no reference
system). Let `H₀`, `V` be as in Lemma 3.2 and `D` any operator with `‖D‖ ≤ 1`, `[H₀, D] = 0` and
`[D, V] P_h = 0` (`h = 16 λ`). For every density operator `ρ₀` supported in `ran P_{λ/2}` and every
`|t| ≤ e^{η n / 2}`, the unitary evolution `ρ_t = e^{-itH} ρ₀ e^{itH}` (`H = H₀ + V`) obeys
`|Tr(D (ρ_t - ρ₀))| ≤ (4 + 2 ε n) e^{-η n / 2}`. (In the paper `D` is the decoded observable, whose
properties are Lemma 2.3.) -/
theorem thm_1_2_c_abstract (H₀ V D : E →L[ℂ] E) (hH₀ : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V)
    (n : ℕ) (hn : 1 ≤ n) (B lam ε : ℝ) (hB : 0 < B) (hlam : 0 < lam) (hVn : ‖V‖ ≤ ε * n)
    (hε : ε ≤ lam / 4) (hband : HasBandwidth H₀ V B) (hD : ‖D‖ ≤ 1) (hDH₀ : D * H₀ = H₀ * D)
    (hDV : (D * V - V * D) * specProj H₀ (16 * lam * n) = 0) (ρ₀ : E →L[ℂ] E) (hρ₀ : IsDensity ρ₀)
    (hsupp : specProj H₀ (lam / 2 * n) * ρ₀ * specProj H₀ (lam / 2 * n) = ρ₀) (t : ℝ)
    (ht : |t| ≤ Real.exp (eta lam B * n / 2)) :
    ‖tr (D * (NormedSpace.exp ((-(t * Complex.I)) • (H₀ + V)) * ρ₀ *
        NormedSpace.exp ((t * Complex.I) • (H₀ + V)) - ρ₀))‖ ≤
      (4 + 2 * ε * n) * Real.exp (-(eta lam B * n / 2)) :=
  thm_1_2_c_abstract_of H₀ V D hH₀ hV n hn B lam ε hB hlam hVn hε hband hD hDH₀ hDV ρ₀ hρ₀ hsupp t ht
    (lemma_3_2 H₀ V hH₀ hV n hn B lam ε hB hlam hVn hε hband (lam / 2) (3 * lam / 2) (by linarith)).2
    (lemma_3_2 H₀ V hH₀ hV n hn B lam ε hB hlam hVn hε hband (3 * lam / 2) (16 * lam)
      (by linarith)).1

/-- **Lemma 5.1(a)** (windows for evolved local operators), abstract form: let `H₀`, `V` be as in
Lemma 3.2 with `B ≤ λ n` (which follows from the paper's `n ≥ n_loc`), and `S` with `‖S‖ ≤ 1` of `H₀`-bandwidth `B`
(as for an operator on at most `r_*` qubits, Lemma 2.3). Then for every real `t` and `j ≥ 0`,
`‖(I - Q_{(j+3)λ}) S(t) Q_{jλ}‖ ≤ 2 e^{-η n}`, where `S(t) = e^{itH} S e^{-itH}`, `H = H₀ + V`. -/
theorem lemma_5_1_a (H₀ V S : E →L[ℂ] E) (hH₀ : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V) (n : ℕ)
    (hn : 1 ≤ n) (B lam ε : ℝ) (hB : 0 < B) (hlam : 0 < lam) (hBn : B ≤ lam * n)
    (hVn : ‖V‖ ≤ ε * n) (hε : ε ≤ lam / 4) (hband : HasBandwidth H₀ V B)
    (hSband : HasBandwidth H₀ S B) (hS : ‖S‖ ≤ 1) (t j : ℝ) (hj : 0 ≤ j) :
    ‖(1 - specProj (H₀ + V) ((j + 3) * lam * n)) * heis (H₀ + V) S t *
        specProj (H₀ + V) (j * lam * n)‖ ≤ 2 * Real.exp (-(eta lam B) * n) :=
  lemma_5_1_a_proof H₀ V S hH₀ hV n hn B lam ε hB hlam hBn hVn hε hband hSband hS t j hj

/-- **Lemma 5.1(b)**, abstract form: under the hypotheses of Lemma 5.1(a), for any `D` with
`‖D‖ ≤ 1`, `[H₀, D] = 0`, `[D, V] P_h = 0` and `[D, S] P_h = 0` (`h = 16 λ`), every real `t` and
`0 ≤ j ≤ 12`: `‖[D, S(t)] Q_{jλ}‖ ≤ (6 + 4 ε n |t|) e^{-η n}`. -/
theorem lemma_5_1_b (H₀ V S D : E →L[ℂ] E) (hH₀ : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V) (n : ℕ)
    (hn : 1 ≤ n) (B lam ε : ℝ) (hB : 0 < B) (hlam : 0 < lam) (hBn : B ≤ lam * n)
    (hVn : ‖V‖ ≤ ε * n) (hε : ε ≤ lam / 4) (hband : HasBandwidth H₀ V B)
    (hSband : HasBandwidth H₀ S B) (hS : ‖S‖ ≤ 1) (hD : ‖D‖ ≤ 1) (hDH₀ : D * H₀ = H₀ * D)
    (hDV : (D * V - V * D) * specProj H₀ (16 * lam * n) = 0)
    (hDS : (D * S - S * D) * specProj H₀ (16 * lam * n) = 0) (t j : ℝ) (hj₀ : 0 ≤ j)
    (hj : j ≤ 12) :
    ‖(D * heis (H₀ + V) S t - heis (H₀ + V) S t * D) * specProj (H₀ + V) (j * lam * n)‖ ≤
      (6 + 4 * ε * n * |t|) * Real.exp (-(eta lam B) * n) :=
  lemma_5_1_b_proof H₀ V S D hH₀ hV n hn B lam ε hB hlam hBn hVn hε hband hSband hS hD hDH₀ hDV hDS t j hj₀ hj

/-- **Lemma 5.1(c)**, abstract form: if `S₁`, `S₂` both satisfy the hypotheses on `S` of
Lemma 5.1(b), then for all real `t₁, t₂` and `0 ≤ j ≤ 9`:
`‖[D, S₁(t₁) S₂(t₂)] Q_{jλ}‖ ≤ (16 + 4 ε n (|t₁| + |t₂|)) e^{-η n}`. -/
theorem lemma_5_1_c (H₀ V S₁ S₂ D : E →L[ℂ] E) (hH₀ : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V)
    (n : ℕ) (hn : 1 ≤ n) (B lam ε : ℝ) (hB : 0 < B) (hlam : 0 < lam) (hBn : B ≤ lam * n)
    (hVn : ‖V‖ ≤ ε * n) (hε : ε ≤ lam / 4) (hband : HasBandwidth H₀ V B)
    (hS₁band : HasBandwidth H₀ S₁ B) (hS₁ : ‖S₁‖ ≤ 1) (hS₂band : HasBandwidth H₀ S₂ B)
    (hS₂ : ‖S₂‖ ≤ 1) (hD : ‖D‖ ≤ 1) (hDH₀ : D * H₀ = H₀ * D)
    (hDV : (D * V - V * D) * specProj H₀ (16 * lam * n) = 0)
    (hDS₁ : (D * S₁ - S₁ * D) * specProj H₀ (16 * lam * n) = 0)
    (hDS₂ : (D * S₂ - S₂ * D) * specProj H₀ (16 * lam * n) = 0) (t₁ t₂ j : ℝ) (hj₀ : 0 ≤ j)
    (hj : j ≤ 9) :
    ‖(D * (heis (H₀ + V) S₁ t₁ * heis (H₀ + V) S₂ t₂) -
          (heis (H₀ + V) S₁ t₁ * heis (H₀ + V) S₂ t₂) * D) * specProj (H₀ + V) (j * lam * n)‖ ≤
      (16 + 4 * ε * n * (|t₁| + |t₂|)) * Real.exp (-(eta lam B) * n) :=
  lemma_5_1_c_proof H₀ V S₁ S₂ D hH₀ hV n hn B lam ε hB hlam hBn hVn hε hband hS₁band hS₁ hS₂band hS₂ hD hDH₀ hDV hDS₁ hDS₂ t₁ t₂ j hj₀ hj

/-- **Section 2.2**, existence of the representatives: every CSS code has a choice of minimum-weight
Pauli representatives of its feasible syndromes, with the identity for the zero syndrome. -/
theorem sec_2_2_reps_exist {n mX mZ : ℕ} (C : CSSCode n mX mZ) : Nonempty C.MinWeightReps :=
  dec_reps_exist C

/-- **Section 2.2**, the decoded observable: for an operator `A` on the code space with `‖A‖ ≤ 1`,
the decoded observable `D = Σ_j E_j A E_j†` satisfies `‖D‖ ≤ 1` and `[H₀, D] = 0`. -/
theorem sec_2_2_decoded_obs {n mX mZ : ℕ} (C : CSSCode n mX mZ) (E : C.MinWeightReps)
    (A : Qubits n →L[ℂ] Qubits n) (hA : C.codeProj * A * C.codeProj = A) (hA₁ : ‖A‖ ≤ 1) :
    ‖C.decObs E A‖ ≤ 1 ∧ C.decObs E A * checkHam C = checkHam C * C.decObs E A :=
  sec_2_2_decoded_obs_proof C E A hA hA₁

/-- **Lemma 2.3**, second assertion (exact local commutator), on `n` qubits: assume (Q1) with
incidence `Δ`, (Q3) with constant `s > 0`, distance at least `d₀ n` with `d₀ > 0`, and
`n > 10 (r Δ / s + r) / d₀` (which follows from the paper's `n ≥ n_loc`). Then for every operator `A` on the code space
and every operator `T` supported on at most `r` qubits, `[D, T] P_h = 0`, where `D` is the decoded
observable of `A` and `P_h = 1{H₀ ≤ h n}` with `h = s d₀ / 5`. -/
theorem lemma_2_3_commutator {n mX mZ : ℕ} (C : CSSCode n mX mZ) (E : C.MinWeightReps) (Δ r : ℕ)
    (hinc : C.IncidenceLe Δ) (s d₀ : ℝ) (hs : 0 < s) (hd₀ : 0 < d₀) (hsound : C.Sound s)
    (hdist : C.DistAtLeast (d₀ * n)) (hn : 10 * ((r : ℝ) * Δ / s + r) / d₀ < n)
    (A : Qubits n →L[ℂ] Qubits n) (hA : C.codeProj * A * C.codeProj = A) (S : Finset (Fin n))
    (hS : S.card ≤ r) (T : Qubits n →L[ℂ] Qubits n) (hT : SupportedOn T S) :
    (C.decObs E A * T - T * C.decObs E A) * specProj (checkHam C) (s * d₀ / 5 * n) = 0 :=
  lemma_2_3_commutator_proof C E Δ r hinc s d₀ hs hd₀ hsound hdist hn A hA S hS T hT

/-- **Theorem 1.1** on `n` qubits, for one decoded observable and no reference system: a CSS code
with (Q1) (incidence `Δ`), (Q3) (constant `s`) and distance at least `d₀ n`; `λ = s d₀ / 80`,
`B = max(1, r Δ)`, `n > 10 (r Δ / s + r) / d₀` and `B ≤ λ n` (both follow from the paper's `n ≥ n_loc`); a perturbation
`V = Σ_j v_j = V†` with each `v_j` on at most `r` qubits, `‖V‖ ≤ ε n`, `ε ≤ λ/4`; `β ≥ 2 log 2 / λ`;
a local generator `L_s(ρ) = -i γ(s) [H, ρ] + Σ_μ T_μ(s) ρ S_μ(s)†` (`H = H₀ + V`) with every `T_μ(s)`
on at most `r` qubits, `Σ_μ S_μ† T_μ = 0` and polynomial rates; positive trace-preserving evolution
maps `Φ_t` fixing the Gibbs state; a density operator `ρ₀` supported in `ran P_{λ/2}` whose evolution
obeys the master equation for `D` in integrated form. Then for the decoded observable `D` of any
operator `A` on the code space with `‖A‖ ≤ 1`: `|Tr(D(Φ_t(ρ₀) - ρ₀))| ≤ e^{-c n}` for
`0 ≤ t ≤ e^{c n}`, `c = κ₀ / 8`, whenever `(1 + √3) · 2 K₀ n^{α₀} (1 + (λ/4) n) ≤ e^{κ₀ n / 4}`. -/
theorem thm_1_1_qubits {n mX mZ : ℕ} (C : CSSCode n mX mZ) (E : C.MinWeightReps) (Δ r : ℕ)
    (hinc : C.IncidenceLe Δ) (s d₀ : ℝ) (hs : 0 < s) (hd₀ : 0 < d₀) (hsound : C.Sound s)
    (hdist : C.DistAtLeast (d₀ * n)) (hn : 10 * ((r : ℝ) * Δ / s + r) / d₀ < n)
    (hBn : max 1 ((r : ℝ) * Δ) ≤ s * d₀ / 80 * n)
    {κ : Type*} [Fintype κ] (v : κ → Qubits n →L[ℂ] Qubits n) (Sv : κ → Finset (Fin n))
    (hv : ∀ j, SupportedOn (v j) (Sv j) ∧ (Sv j).card ≤ r) (hV : IsSelfAdjoint (∑ j, v j))
    (ε β K₀ α₀ : ℝ) (hK₀ : 0 < K₀) (hVn : ‖∑ j, v j‖ ≤ ε * n) (hε : ε ≤ s * d₀ / 80 / 4)
    (hβ : 2 * Real.log 2 / (s * d₀ / 80) ≤ β)
    (A : Qubits n →L[ℂ] Qubits n) (hA : C.codeProj * A * C.codeProj = A) (hA₁ : ‖A‖ ≤ 1)
    {ι : Type*} [Fintype ι] (γ : ℝ → ℝ) (T S : ℝ → ι → Qubits n →L[ℂ] Qubits n)
    (ST : ℝ → ι → Finset (Fin n)) (hT : ∀ u μ, SupportedOn (T u μ) (ST u μ) ∧ (ST u μ).card ≤ r)
    (htrace : ∀ u, ∑ μ, star (S u μ) * T u μ = 0)
    (hrate : ∀ᵐ u ∂MeasureTheory.volume, 0 ≤ u →
      |γ u| ≤ K₀ * n ^ α₀ ∧ ∑ μ, ‖T u μ‖ * ‖S u μ‖ ≤ K₀ * n ^ α₀)
    (Φ : ℝ → (Qubits n →L[ℂ] Qubits n) →ₗ[ℂ] (Qubits n →L[ℂ] Qubits n))
    (hΦpos : ∀ t, 0 ≤ t → ∀ X : Qubits n →L[ℂ] Qubits n, X.IsPositive → (Φ t X).IsPositive)
    (hΦtr : ∀ t, 0 ≤ t → ∀ X : Qubits n →L[ℂ] Qubits n, tr (Φ t X) = tr X)
    (hΦgibbs : ∀ t, 0 ≤ t →
      Φ t (gibbsState β (checkHam C + ∑ j, v j)) = gibbsState β (checkHam C + ∑ j, v j))
    (ρ₀ : Qubits n →L[ℂ] Qubits n) (hρ₀ : IsDensity ρ₀)
    (hsupp : specProj (checkHam C) (s * d₀ / 80 / 2 * n) * ρ₀ *
      specProj (checkHam C) (s * d₀ / 80 / 2 * n) = ρ₀)
    (hint : ∀ t, 0 ≤ t → IntervalIntegrable (fun u => tr (C.decObs E A *
      lindbladLocal (γ u) (checkHam C + ∑ j, v j) (T u) (S u) (Φ u ρ₀))) MeasureTheory.volume 0 t)
    (hmaster : ∀ t, 0 ≤ t → tr (C.decObs E A * Φ t ρ₀) - tr (C.decObs E A * ρ₀) =
      ∫ u in (0 : ℝ)..t, tr (C.decObs E A *
        lindbladLocal (γ u) (checkHam C + ∑ j, v j) (T u) (S u) (Φ u ρ₀)))
    (hsize : (1 + Real.sqrt 3) * (2 * K₀ * n ^ α₀ * (1 + s * d₀ / 80 / 4 * n)) ≤
      Real.exp (kappa0 (s * d₀ / 80) (max 1 ((r : ℝ) * Δ)) * n / 4))
    (t : ℝ) (ht₀ : 0 ≤ t) (ht : t ≤ Real.exp (kappa0 (s * d₀ / 80) (max 1 ((r : ℝ) * Δ)) / 8 * n)) :
    ‖tr (C.decObs E A * (Φ t ρ₀ - ρ₀))‖ ≤
      Real.exp (-(kappa0 (s * d₀ / 80) (max 1 ((r : ℝ) * Δ)) / 8) * n) :=
  thm_1_1_qubits_of C E Δ r hinc s d₀ hs hd₀ hsound hdist hn hBn v Sv hv hV ε β K₀ α₀ hK₀ hVn hε hβ A hA
    hA₁ γ T S ST hT htrace hrate Φ hΦpos hΦtr hΦgibbs ρ₀ hρ₀ hsupp hint hmaster hsize t ht₀ ht
    (@sec_2_2_decoded_obs n mX mZ) (@lemma_2_3_commutator n mX mZ) (@thm_1_1_abstract (Qubits n) _ _ _ _)

/-- **Theorem 1.2(c)** on `n` qubits, for one decoded observable and no reference system: under the
code, perturbation and size hypotheses of `thm_1_1_qubits` (without `B ≤ λ n`), for every operator
`A` on the code space with `‖A‖ ≤ 1`, every density operator `ρ₀` supported in `ran P_{λ/2}` and
every `|t| ≤ e^{η n / 2}`: `|Tr(D (e^{-itH} ρ₀ e^{itH} - ρ₀))| ≤ (4 + 2 ε n) e^{-η n / 2}`. -/
theorem thm_1_2_c_qubits {n mX mZ : ℕ} (C : CSSCode n mX mZ) (E : C.MinWeightReps) (Δ r : ℕ)
    (hinc : C.IncidenceLe Δ) (s d₀ : ℝ) (hs : 0 < s) (hd₀ : 0 < d₀) (hsound : C.Sound s)
    (hdist : C.DistAtLeast (d₀ * n)) (hn : 10 * ((r : ℝ) * Δ / s + r) / d₀ < n)
    {κ : Type*} [Fintype κ] (v : κ → Qubits n →L[ℂ] Qubits n) (Sv : κ → Finset (Fin n))
    (hv : ∀ j, SupportedOn (v j) (Sv j) ∧ (Sv j).card ≤ r) (hV : IsSelfAdjoint (∑ j, v j))
    (ε : ℝ) (hVn : ‖∑ j, v j‖ ≤ ε * n) (hε : ε ≤ s * d₀ / 80 / 4)
    (A : Qubits n →L[ℂ] Qubits n) (hA : C.codeProj * A * C.codeProj = A) (hA₁ : ‖A‖ ≤ 1)
    (ρ₀ : Qubits n →L[ℂ] Qubits n) (hρ₀ : IsDensity ρ₀)
    (hsupp : specProj (checkHam C) (s * d₀ / 80 / 2 * n) * ρ₀ *
      specProj (checkHam C) (s * d₀ / 80 / 2 * n) = ρ₀) (t : ℝ)
    (ht : |t| ≤ Real.exp (eta (s * d₀ / 80) (max 1 ((r : ℝ) * Δ)) * n / 2)) :
    ‖tr (C.decObs E A * (NormedSpace.exp ((-(t * Complex.I)) • (checkHam C + ∑ j, v j)) * ρ₀ *
        NormedSpace.exp ((t * Complex.I) • (checkHam C + ∑ j, v j)) - ρ₀))‖ ≤
      (4 + 2 * ε * n) * Real.exp (-(eta (s * d₀ / 80) (max 1 ((r : ℝ) * Δ)) * n / 2)) :=
  thm_1_2_c_qubits_of C E Δ r hinc s d₀ hs hd₀ hsound hdist hn v Sv hv hV ε hVn hε A hA hA₁ ρ₀ hρ₀ hsupp t
    ht (@sec_2_2_decoded_obs n mX mZ) (@lemma_2_3_commutator n mX mZ)
    (@thm_1_2_c_abstract (Qubits n) _ _ _ _)

/-- **Section 2.2** with a reference system `R`: for an operator `A` on `Qubits n ⊗ R` supported on
`(code space) ⊗ R` with `‖A‖ ≤ 1`, the decoded observable `D = (𝒟† ⊗ id_R)(A)` satisfies `‖D‖ ≤ 1`
and `[H₀ ⊗ I, D] = 0`. -/
theorem sec_2_2_decoded_obs_ref {n mX mZ : ℕ} (C : CSSCode n mX mZ) (E : C.MinWeightReps)
    (R : Type*) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
    (A : (Qubits n ⊗[ℂ] R) →L[ℂ] (Qubits n ⊗[ℂ] R))
    (hA : C.codeProj.rTensor R * A * C.codeProj.rTensor R = A) (hA₁ : ‖A‖ ≤ 1) :
    ‖C.decObsRef E R A‖ ≤ 1 ∧
      C.decObsRef E R A * (checkHam C).rTensor R = (checkHam C).rTensor R * C.decObsRef E R A :=
  sec_2_2_decoded_obs_ref_proof C E R A hA hA₁

/-- **Lemma 2.3**, second assertion, with a reference system `R`: under the hypotheses of
`lemma_2_3_commutator`, for every operator `A` on `(code space) ⊗ R` and every `T` supported on at
most `r` qubits, `[D, T ⊗ I] (P_h ⊗ I) = 0` for the decoded observable `D = (𝒟† ⊗ id_R)(A)`. -/
theorem lemma_2_3_commutator_ref {n mX mZ : ℕ} (C : CSSCode n mX mZ) (E : C.MinWeightReps)
    (Δ r : ℕ) (hinc : C.IncidenceLe Δ) (s d₀ : ℝ) (hs : 0 < s) (hd₀ : 0 < d₀)
    (hsound : C.Sound s) (hdist : C.DistAtLeast (d₀ * n)) (hn : 10 * ((r : ℝ) * Δ / s + r) / d₀ < n)
    (R : Type*) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
    (A : (Qubits n ⊗[ℂ] R) →L[ℂ] (Qubits n ⊗[ℂ] R))
    (hA : C.codeProj.rTensor R * A * C.codeProj.rTensor R = A) (S : Finset (Fin n)) (hS : S.card ≤ r)
    (T : Qubits n →L[ℂ] Qubits n) (hT : SupportedOn T S) :
    (C.decObsRef E R A * T.rTensor R - T.rTensor R * C.decObsRef E R A) *
      (specProj (checkHam C) (s * d₀ / 5 * n)).rTensor R = 0 :=
  lemma_2_3_commutator_ref_proof C E Δ r hinc s d₀ hs hd₀ hsound hdist hn R A hA S hS T hT

/-- **Theorem 1.1** on `n` qubits with a reference system `R`, for every decoded test: under the
hypotheses of `thm_1_1_qubits`, let `ω_t` (`t ≥ 0`) be density operators on `Qubits n ⊗ R` whose
physical marginals `ρ̄_t` (`Tr((X ⊗ I) ω_t) = Tr(X ρ̄_t)` for all `X`) evolve as `ρ̄_t = Φ_t(ρ̄_0)`, with
`ρ̄_0` supported in `ran P_{λ/2}`, and whose evolution obeys the master equation for `D` with the
generator `L_s ⊗ id_R` in integrated form. Then for every operator `A` on `(code space) ⊗ R` with
`‖A‖ ≤ 1` and `D = (𝒟† ⊗ id_R)(A)`: `|Tr(D(ω_t - ω_0))| ≤ e^{-c n}` for `0 ≤ t ≤ e^{c n}`. -/
theorem thm_1_1_qubits_ref {n mX mZ : ℕ} (C : CSSCode n mX mZ) (E : C.MinWeightReps) (Δ r : ℕ)
    (hinc : C.IncidenceLe Δ) (s d₀ : ℝ) (hs : 0 < s) (hd₀ : 0 < d₀) (hsound : C.Sound s)
    (hdist : C.DistAtLeast (d₀ * n)) (hn : 10 * ((r : ℝ) * Δ / s + r) / d₀ < n)
    (hBn : max 1 ((r : ℝ) * Δ) ≤ s * d₀ / 80 * n)
    {κ : Type*} [Fintype κ] (v : κ → Qubits n →L[ℂ] Qubits n) (Sv : κ → Finset (Fin n))
    (hv : ∀ j, SupportedOn (v j) (Sv j) ∧ (Sv j).card ≤ r) (hV : IsSelfAdjoint (∑ j, v j))
    (ε β K₀ α₀ : ℝ) (hK₀ : 0 < K₀) (hVn : ‖∑ j, v j‖ ≤ ε * n) (hε : ε ≤ s * d₀ / 80 / 4)
    (hβ : 2 * Real.log 2 / (s * d₀ / 80) ≤ β)
    {ι : Type*} [Fintype ι] (γ : ℝ → ℝ) (T S : ℝ → ι → Qubits n →L[ℂ] Qubits n)
    (ST : ℝ → ι → Finset (Fin n)) (hT : ∀ u μ, SupportedOn (T u μ) (ST u μ) ∧ (ST u μ).card ≤ r)
    (htrace : ∀ u, ∑ μ, star (S u μ) * T u μ = 0)
    (hrate : ∀ᵐ u ∂MeasureTheory.volume, 0 ≤ u →
      |γ u| ≤ K₀ * n ^ α₀ ∧ ∑ μ, ‖T u μ‖ * ‖S u μ‖ ≤ K₀ * n ^ α₀)
    (Φ : ℝ → (Qubits n →L[ℂ] Qubits n) →ₗ[ℂ] (Qubits n →L[ℂ] Qubits n))
    (hΦpos : ∀ t, 0 ≤ t → ∀ X : Qubits n →L[ℂ] Qubits n, X.IsPositive → (Φ t X).IsPositive)
    (hΦtr : ∀ t, 0 ≤ t → ∀ X : Qubits n →L[ℂ] Qubits n, tr (Φ t X) = tr X)
    (hΦgibbs : ∀ t, 0 ≤ t →
      Φ t (gibbsState β (checkHam C + ∑ j, v j)) = gibbsState β (checkHam C + ∑ j, v j))
    (R : Type*) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
    (ρbar : ℝ → Qubits n →L[ℂ] Qubits n) (hρbar : IsDensity (ρbar 0))
    (hsupp : specProj (checkHam C) (s * d₀ / 80 / 2 * n) * ρbar 0 *
      specProj (checkHam C) (s * d₀ / 80 / 2 * n) = ρbar 0)
    (hevol : ∀ t, 0 ≤ t → ρbar t = Φ t (ρbar 0))
    (ω : ℝ → (Qubits n ⊗[ℂ] R) →L[ℂ] (Qubits n ⊗[ℂ] R)) (hω : ∀ t, 0 ≤ t → IsDensity (ω t))
    (hmarg : ∀ t, 0 ≤ t → ∀ X : Qubits n →L[ℂ] Qubits n, tr (X.rTensor R * ω t) = tr (X * ρbar t))
    (A : (Qubits n ⊗[ℂ] R) →L[ℂ] (Qubits n ⊗[ℂ] R))
    (hA : C.codeProj.rTensor R * A * C.codeProj.rTensor R = A) (hA₁ : ‖A‖ ≤ 1)
    (hint : ∀ t, 0 ≤ t → IntervalIntegrable (fun u => tr (C.decObsRef E R A *
      lindbladLocal (γ u) ((checkHam C + ∑ j, v j).rTensor R) (fun μ => (T u μ).rTensor R)
        (fun μ => (S u μ).rTensor R) (ω u))) MeasureTheory.volume 0 t)
    (hmaster : ∀ t, 0 ≤ t → tr (C.decObsRef E R A * ω t) - tr (C.decObsRef E R A * ω 0) =
      ∫ u in (0 : ℝ)..t, tr (C.decObsRef E R A *
        lindbladLocal (γ u) ((checkHam C + ∑ j, v j).rTensor R) (fun μ => (T u μ).rTensor R)
          (fun μ => (S u μ).rTensor R) (ω u)))
    (hsize : (1 + Real.sqrt 3) * (2 * K₀ * n ^ α₀ * (1 + s * d₀ / 80 / 4 * n)) ≤
      Real.exp (kappa0 (s * d₀ / 80) (max 1 ((r : ℝ) * Δ)) * n / 4))
    (t : ℝ) (ht₀ : 0 ≤ t) (ht : t ≤ Real.exp (kappa0 (s * d₀ / 80) (max 1 ((r : ℝ) * Δ)) / 8 * n)) :
    ‖tr (C.decObsRef E R A * (ω t - ω 0))‖ ≤
      Real.exp (-(kappa0 (s * d₀ / 80) (max 1 ((r : ℝ) * Δ)) / 8) * n) :=
  thm_1_1_qubits_ref_proof C E Δ r hinc s d₀ hs hd₀ hsound hdist hn hBn v Sv hv hV ε β K₀ α₀ hK₀ hVn hε hβ γ T S ST hT htrace hrate Φ hΦpos hΦtr hΦgibbs R ρbar hρbar hsupp hevol ω hω hmarg A hA hA₁ hint hmaster hsize t ht₀ ht

/-- **Theorem 1.2(c)** on `n` qubits with a reference system `R`, for every decoded test: under the
code and perturbation hypotheses of `thm_1_2_c_qubits`, for every density operator `ω₀` on
`Qubits n ⊗ R` supported in `ran(P_{λ/2} ⊗ I)`, every operator `A` on `(code space) ⊗ R` with
`‖A‖ ≤ 1` and every `|t| ≤ e^{η n / 2}`:
`|Tr(D ((e^{-itH} ⊗ I) ω₀ (e^{itH} ⊗ I) - ω₀))| ≤ (4 + 2 ε n) e^{-η n / 2}`, `D = (𝒟† ⊗ id_R)(A)`. -/
theorem thm_1_2_c_qubits_ref {n mX mZ : ℕ} (C : CSSCode n mX mZ) (E : C.MinWeightReps) (Δ r : ℕ)
    (hinc : C.IncidenceLe Δ) (s d₀ : ℝ) (hs : 0 < s) (hd₀ : 0 < d₀) (hsound : C.Sound s)
    (hdist : C.DistAtLeast (d₀ * n)) (hn : 10 * ((r : ℝ) * Δ / s + r) / d₀ < n)
    {κ : Type*} [Fintype κ] (v : κ → Qubits n →L[ℂ] Qubits n) (Sv : κ → Finset (Fin n))
    (hv : ∀ j, SupportedOn (v j) (Sv j) ∧ (Sv j).card ≤ r) (hV : IsSelfAdjoint (∑ j, v j))
    (ε : ℝ) (hVn : ‖∑ j, v j‖ ≤ ε * n) (hε : ε ≤ s * d₀ / 80 / 4)
    (R : Type*) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
    (A : (Qubits n ⊗[ℂ] R) →L[ℂ] (Qubits n ⊗[ℂ] R))
    (hA : C.codeProj.rTensor R * A * C.codeProj.rTensor R = A) (hA₁ : ‖A‖ ≤ 1)
    (ω₀ : (Qubits n ⊗[ℂ] R) →L[ℂ] (Qubits n ⊗[ℂ] R)) (hω₀ : IsDensity ω₀)
    (hsupp : (specProj (checkHam C) (s * d₀ / 80 / 2 * n)).rTensor R * ω₀ *
      (specProj (checkHam C) (s * d₀ / 80 / 2 * n)).rTensor R = ω₀) (t : ℝ)
    (ht : |t| ≤ Real.exp (eta (s * d₀ / 80) (max 1 ((r : ℝ) * Δ)) * n / 2)) :
    ‖tr (C.decObsRef E R A *
        ((NormedSpace.exp ((-(t * Complex.I)) • (checkHam C + ∑ j, v j))).rTensor R * ω₀ *
          (NormedSpace.exp ((t * Complex.I) • (checkHam C + ∑ j, v j))).rTensor R - ω₀))‖ ≤
      (4 + 2 * ε * n) * Real.exp (-(eta (s * d₀ / 80) (max 1 ((r : ℝ) * Δ)) * n / 2)) :=
  thm_1_2_c_qubits_ref_proof C E Δ r hinc s d₀ hs hd₀ hsound hdist hn v Sv hv hV ε hVn hε R A hA hA₁ ω₀ hω₀ hsupp t ht

/-- **Theorem 1.1**, the threshold `n₀`: for constants `K₀, κ₀, ε₀ > 0` and any `α₀`, the size condition
`(1 + √3) · 2 K₀ n^{α₀} (1 + ε₀ n) ≤ e^{κ₀ n / 4}` of Lemma 4.2 holds for all sufficiently large `n`. -/
theorem thm_1_1_n0 (K₀ α₀ κ₀ ε₀ : ℝ) (hK₀ : 0 < K₀) (hκ₀ : 0 < κ₀) (hε₀ : 0 < ε₀) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      (1 + Real.sqrt 3) * (2 * K₀ * (n : ℝ) ^ α₀ * (1 + ε₀ * n)) ≤ Real.exp (κ₀ * n / 4) :=
  thm_1_1_n0_proof K₀ α₀ κ₀ ε₀ hK₀ hκ₀ hε₀

end PassiveMemory
