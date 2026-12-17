-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Proofs.DecoderReference
public import PassiveMemory.Proofs.Storage
public import PassiveMemory.Proofs.Transfer
public import PassiveMemory.Proofs.Confinement
public import PassiveMemory.Proofs.Unitary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Storage in the presence of a reference register

Confinement is needed only for the physical marginal. The joint trajectory itself
need not be the output of a Gibbs-preserving channel on the enlarged space.
-/

@[expose] public section
namespace PassiveMemory

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
local notation "Joint" => F →L[ℂ] F

theorem dec_joint_bound [FiniteDimensional ℂ F] (H₀ V D P Q : Joint) (hQ : IsSelfAdjoint Q)
    (hQQ : Q * Q = Q) (n : ℕ) (hn : 1 ≤ n) (B lam K₀ α₀ : ℝ)
    (hB : 0 < B) (hlam : 0 < lam) (hK₀ : 0 < K₀)
    (hV : ‖V‖ ≤ lam / 4 * n) (hD : ‖D‖ ≤ 1) (hDH₀ : D * H₀ = H₀ * D)
    (hDV : (D * V - V * D) * P = 0)
    {ι : Type*} [Fintype ι] (γ : ℝ → ℝ) (T S : ℝ → ι → Joint)
    (hDT : ∀ s μ, (D * T s μ - T s μ * D) * P = 0)
    (htrace : ∀ s, ∑ μ, star (S s μ) * T s μ = 0)
    (hrate : ∀ᵐ s ∂MeasureTheory.volume, 0 ≤ s →
      |γ s| ≤ K₀ * n ^ α₀ ∧ ∑ μ, ‖T s μ‖ * ‖S s μ‖ ≤ K₀ * n ^ α₀)
    (ω : ℝ → Joint) (hω : ∀ s, 0 ≤ s → IsDensity (ω s))
    (hint : ∀ t, 0 ≤ t → IntervalIntegrable
      (fun s => tr (D * lindbladLocal (γ s) (H₀ + V) (T s) (S s) (ω s))) MeasureTheory.volume 0 t)
    (hmaster : ∀ t, 0 ≤ t → tr (D * ω t) - tr (D * ω 0) =
      ∫ s in (0 : ℝ)..t, tr (D * lindbladLocal (γ s) (H₀ + V) (T s) (S s) (ω s)))
    (hsize : (1 + Real.sqrt 3) * (2 * K₀ * n ^ α₀ * (1 + lam / 4 * n)) ≤
      Real.exp (kappa0 lam B * n / 4))
    (hwin : ‖(1 - P) * Q‖ ≤ Real.exp (-(eta lam B) * n))
    (hconf : ∀ t, 0 ≤ t → (tr ((1 - Q) * ω t)).re ≤ 3 * Real.exp (-(kappa0 lam B) * n))
    (t : ℝ) (ht₀ : 0 ≤ t) (ht : t ≤ Real.exp (kappa0 lam B / 8 * n)) :
    ‖tr (D * (ω t - ω 0))‖ ≤ Real.exp (-(kappa0 lam B / 8) * n) := by
  let M := fun u => th_dualOp (γ u) (H₀ + V) D (T u) (S u)
  let p := 2 * K₀ * (n : ℝ) ^ α₀ * (1 + lam / 4 * n)
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hp : 0 < p := by unfold p; positivity
  have hlog := Real.log_pos one_lt_two
  have hκ : 0 < kappa0 lam B := lt_min (div_pos (mul_pos hlam hlog) (by positivity)) hlog
  have hdiff : (fun s => tr (D * lindbladLocal (γ s) (H₀ + V) (T s) (S s) (ω s))) =
      fun s => tr (M s * ω s) :=
    funext fun s => th_duality _ _ _ _ _ (htrace s) _
  rw [hdiff] at hint hmaster
  have hM : ∀ᵐ u ∂MeasureTheory.volume, 0 ≤ u →
      ‖M u‖ ≤ p ∧ ‖M u * Q‖ ≤ p * Real.exp (-kappa0 lam B * n / 2) := by
    filter_upwards [hrate] with u hu hu0
    obtain ⟨hγ, hTS⟩ := hu hu0
    have hnorm : ‖M u‖ ≤ p := by
      unfold p
      rw [mul_assoc (2 : ℝ) K₀]
      exact th_dualOp_norm_le _ _ _ _ _ _ hD hDH₀ _ _ hγ hTS hV
    have hMP : M u * P = 0 := th_dualOp_mul_proj _ _ _ _ _ _ _ hDH₀ hDV (hDT u)
    have hsplit : M u * Q = M u * ((1 - P) * Q) := by
      rw [← mul_assoc, mul_sub, mul_one, hMP, sub_zero]
    have he : Real.exp (-eta lam B * n) ≤ Real.exp (-kappa0 lam B * n / 2) := by
      apply Real.exp_le_exp.mpr
      have hκη : kappa0 lam B ≤ eta lam B := min_le_left _ _
      linarith only [mul_le_mul_of_nonneg_right hκη hn0.le, mul_pos hκ hn0]
    refine ⟨hnorm, ?_⟩
    rw [hsplit]
    exact (norm_mul_le _ _).trans (mul_le_mul hnorm (hwin.trans he) (norm_nonneg _) hp.le)
  exact lemma_4_2_observable_proof Q D hQ hQQ ω M n _ p hκ hp hω hconf hM hint hmaster hsize t ht₀ ht

variable {n mX mZ : ℕ} (C : CSSCode n mX mZ) (E : C.MinWeightReps)
variable (φ : (Qubits n →L[ℂ] Qubits n) →⋆ₐ[ℂ] (F →L[ℂ] F))
local notation "Op" => Qubits n →L[ℂ] Qubits n

/-- Locality gives the low-energy commutator for an entire perturbation. -/
theorem dec_joint_perturbation (Δ r : ℕ) (hinc : C.IncidenceLe Δ)
    (s d₀ : ℝ) (hs : 0 < s) (hd₀ : 0 < d₀) (hsound : C.Sound s)
    (hdist : C.DistAtLeast (d₀ * n)) (hn : 10 * ((r : ℝ) * Δ / s + r) / d₀ < n)
    {κ : Type*} [Fintype κ] (v : κ → Op) (Sv : κ → Finset (Fin n))
    (hv : ∀ j, SupportedOn (v j) (Sv j) ∧ (Sv j).card ≤ r)
    (A : Joint) (hA : φ C.codeProj * A * φ C.codeProj = A) :
    (dec_amp C E φ A * φ (∑ j, v j) - φ (∑ j, v j) * dec_amp C E φ A) *
      φ (specProj (checkHam C) (16 * (s * d₀ / 80) * n)) = 0 := by
  rw [tq_cut, map_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_mul]
  exact Finset.sum_eq_zero fun j _ =>
    dec_amp_local C E φ Δ r hinc s d₀ hs hd₀ hsound hdist hn A hA (Sv j) (hv j).2 (v j) (hv j).1

/-- The exponential intertwines with the representation, as do spectral cuts. -/
theorem dec_map_exp (c : ℂ) (H : Op) : φ (NormedSpace.exp (c • H)) =
    NormedSpace.exp (c • φ H) := by
  let : NormedAlgebra ℚ Op := .restrictScalars ℚ ℂ _
  let : NormedAlgebra ℚ Joint := .restrictScalars ℚ ℂ _
  have hc : Continuous φ := φ.toAlgHom.toLinearMap.continuous_of_finiteDimensional
  rw [NormedSpace.map_exp φ hc, map_smul]

theorem dec_map_band {H V : Op} (hH : IsSelfAdjoint H) {B : ℝ} (hb : HasBandwidth H V B) :
    HasBandwidth (φ H) (φ V) B := by
  intro t
  have h := congrArg φ (hb t)
  rw [map_mul, map_mul, map_sub, map_one, specProj_map φ hH, specProj_map φ hH, map_zero] at h
  exact h

end PassiveMemory
