-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Proofs.JointDynamics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Storage estimates for an enlarged system with the same physical algebra -/

@[expose] public section
namespace PassiveMemory

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [FiniteDimensional ℂ F]
variable {n mX mZ : ℕ} (C : CSSCode n mX mZ) (E : C.MinWeightReps)
variable (φ : (Qubits n →L[ℂ] Qubits n) →⋆ₐ[ℂ] (F →L[ℂ] F))
local notation "Joint" => F →L[ℂ] F
local notation "Op" => Qubits n →L[ℂ] Qubits n

theorem dec_thm_1_2_c_qubits_ref (hφ : ∀ X, ‖φ X‖ ≤ ‖X‖) (Δ r : ℕ)
    (hinc : C.IncidenceLe Δ) (s d₀ : ℝ) (hs : 0 < s) (hd₀ : 0 < d₀) (hsound : C.Sound s)
    (hdist : C.DistAtLeast (d₀ * n)) (hn : 10 * ((r : ℝ) * Δ / s + r) / d₀ < n)
    {κ : Type*} [Fintype κ] (v : κ → Op) (Sv : κ → Finset (Fin n))
    (hv : ∀ j, SupportedOn (v j) (Sv j) ∧ (Sv j).card ≤ r) (hV : IsSelfAdjoint (∑ j, v j))
    (ε : ℝ) (hVn : ‖∑ j, v j‖ ≤ ε * n) (hε : ε ≤ s * d₀ / 80 / 4)
    (A : Joint)
    (hA : φ C.codeProj * A * φ C.codeProj = A) (hA₁ : ‖A‖ ≤ 1)
    (ω₀ : Joint) (hω₀ : IsDensity ω₀)
    (hsupp : φ (specProj (checkHam C) (s * d₀ / 80 / 2 * n)) * ω₀ *
      φ (specProj (checkHam C) (s * d₀ / 80 / 2 * n)) = ω₀) (t : ℝ)
    (ht : |t| ≤ Real.exp (eta (s * d₀ / 80) (max 1 ((r : ℝ) * Δ)) * n / 2)) :
    ‖tr (dec_amp C E φ A *
        (φ (NormedSpace.exp ((-(t * Complex.I)) • (checkHam C + ∑ j, v j))) * ω₀ *
          φ (NormedSpace.exp ((t * Complex.I) • (checkHam C + ∑ j, v j))) - ω₀))‖ ≤
      (4 + 2 * ε * n) * Real.exp (-(eta (s * d₀ / 80) (max 1 ((r : ℝ) * Δ)) * n / 2)) := by
  let lam := s * d₀ / 80
  let B := max 1 ((r : ℝ) * Δ)
  let H₀ := checkHam C
  let V := ∑ j, v j
  let D := dec_amp C E φ A
  have hH₀ : IsSelfAdjoint H₀ := qb_checkHam_selfAdjoint C
  have hB : 0 < B := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hlam : 0 < lam := by unfold lam; positivity
  have hn₁ : 1 ≤ n := tq_one_le hs hd₀ hn
  have hband : HasBandwidth H₀ V B := tq_band C Δ r hinc v Sv hv
  have hD : ‖D‖ ≤ 1 := dec_amp_norm C E φ hA hA₁
  have hc : D * φ H₀ = φ H₀ * D := dec_amp_commutes C E φ hA
  have hdv := dec_joint_perturbation C E φ Δ r hinc s d₀ hs hd₀ hsound hdist hn v Sv hv A hA
  have hband' := dec_map_band φ hH₀ hband
  have hnV : ‖φ V‖ ≤ ε * n := (hφ V).trans hVn
  have hwin := lemma_3_2_proof (φ H₀) (φ V) (hH₀.map φ) (hV.map φ) n hn₁ B lam ε hB
    hlam hnV hε hband'
  rw [specProj_map φ (qb_checkHam_selfAdjoint C)] at hsupp hdv
  rw [dec_map_exp, dec_map_exp, map_add]
  exact thm_1_2_c_abstract_of (φ H₀) (φ V) D (hH₀.map φ) (hV.map φ) n hn₁ B lam ε hB
    hlam hnV hε hband' hD hc hdv ω₀ hω₀ hsupp t ht
    (hwin (lam / 2) (3 * lam / 2) (by linarith)).2
    (hwin (3 * lam / 2) (16 * lam) (by linarith)).1

theorem dec_thm_1_1_qubits_ref (hφ : ∀ X, ‖φ X‖ ≤ ‖X‖) (Δ r : ℕ)
    (hinc : C.IncidenceLe Δ) (s d₀ : ℝ) (hs : 0 < s) (hd₀ : 0 < d₀) (hsound : C.Sound s)
    (hdist : C.DistAtLeast (d₀ * n)) (hn : 10 * ((r : ℝ) * Δ / s + r) / d₀ < n)
    {κ : Type*} [Fintype κ] (v : κ → Op) (Sv : κ → Finset (Fin n))
    (hv : ∀ j, SupportedOn (v j) (Sv j) ∧ (Sv j).card ≤ r) (hV : IsSelfAdjoint (∑ j, v j))
    (ε β K₀ α₀ : ℝ) (hK₀ : 0 < K₀) (hVn : ‖∑ j, v j‖ ≤ ε * n) (hε : ε ≤ s * d₀ / 80 / 4)
    (hβ : 2 * Real.log 2 / (s * d₀ / 80) ≤ β)
    {ι : Type*} [Fintype ι] (γ : ℝ → ℝ) (T S : ℝ → ι → Op)
    (ST : ℝ → ι → Finset (Fin n)) (hT : ∀ u μ, SupportedOn (T u μ) (ST u μ) ∧ (ST u μ).card ≤ r)
    (htrace : ∀ u, ∑ μ, star (S u μ) * T u μ = 0)
    (hrate : ∀ᵐ u ∂MeasureTheory.volume, 0 ≤ u →
      |γ u| ≤ K₀ * n ^ α₀ ∧ ∑ μ, ‖T u μ‖ * ‖S u μ‖ ≤ K₀ * n ^ α₀)
    (Φ : ℝ → (Op) →ₗ[ℂ] (Op))
    (hΦpos : ∀ t, 0 ≤ t → ∀ X : Op, X.IsPositive → (Φ t X).IsPositive)
    (hΦtr : ∀ t, 0 ≤ t → ∀ X : Op, tr (Φ t X) = tr X)
    (hΦgibbs : ∀ t, 0 ≤ t →
      Φ t (gibbsState β (checkHam C + ∑ j, v j)) = gibbsState β (checkHam C + ∑ j, v j))
    (ρbar : ℝ → Op) (hρbar : IsDensity (ρbar 0))
    (hsupp : specProj (checkHam C) (s * d₀ / 80 / 2 * n) * ρbar 0 *
      specProj (checkHam C) (s * d₀ / 80 / 2 * n) = ρbar 0)
    (hevol : ∀ t, 0 ≤ t → ρbar t = Φ t (ρbar 0))
    (ω : ℝ → Joint) (hω : ∀ t, 0 ≤ t → IsDensity (ω t))
    (hmarg : ∀ t, 0 ≤ t → ∀ X : Op, tr (φ X * ω t) = tr (X * ρbar t))
    (A : Joint)
    (hA : φ C.codeProj * A * φ C.codeProj = A) (hA₁ : ‖A‖ ≤ 1)
    (hint : ∀ t, 0 ≤ t → IntervalIntegrable (fun u => tr (dec_amp C E φ A *
      lindbladLocal (γ u) (φ (checkHam C + ∑ j, v j)) (fun μ => φ (T u μ))
        (fun μ => φ (S u μ)) (ω u))) MeasureTheory.volume 0 t)
    (hmaster : ∀ t, 0 ≤ t → tr (dec_amp C E φ A * ω t) - tr (dec_amp C E φ A * ω 0) =
      ∫ u in (0 : ℝ)..t, tr (dec_amp C E φ A *
        lindbladLocal (γ u) (φ (checkHam C + ∑ j, v j)) (fun μ => φ (T u μ))
          (fun μ => φ (S u μ)) (ω u)))
    (hsize : (1 + Real.sqrt 3) * (2 * K₀ * n ^ α₀ * (1 + s * d₀ / 80 / 4 * n)) ≤
      Real.exp (kappa0 (s * d₀ / 80) (max 1 ((r : ℝ) * Δ)) * n / 4))
    (t : ℝ) (ht₀ : 0 ≤ t) (ht : t ≤ Real.exp (kappa0 (s * d₀ / 80) (max 1 ((r : ℝ) * Δ)) / 8 * n)) :
    ‖tr (dec_amp C E φ A * (ω t - ω 0))‖ ≤
      Real.exp (-(kappa0 (s * d₀ / 80) (max 1 ((r : ℝ) * Δ)) / 8) * n) := by
  let lam := s * d₀ / 80
  let B := max 1 ((r : ℝ) * Δ)
  let H₀ := checkHam C
  let V := ∑ j, v j
  let D := dec_amp C E φ A
  have hH₀ : IsSelfAdjoint H₀ := qb_checkHam_selfAdjoint C
  have hB : 0 < B := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hlam : 0 < lam := by unfold lam; positivity
  have hn₁ : 1 ≤ n := tq_one_le hs hd₀ hn
  have hband : HasBandwidth H₀ V B := tq_band C Δ r hinc v Sv hv
  have hD : ‖D‖ ≤ 1 := dec_amp_norm C E φ hA hA₁
  have hc : D * φ H₀ = φ H₀ * D := dec_amp_commutes C E φ hA
  have hdv := dec_joint_perturbation C E φ Δ r hinc s d₀ hs hd₀ hsound hdist hn v Sv hv A hA
  let P := specProj H₀ (16 * lam * n)
  let Q := specProj (H₀ + V) (5 * lam / 2 * n)
  have hwin := lemma_3_2_proof H₀ V hH₀ hV n hn₁ B lam ε hB hlam hVn hε hband
  have hq : IsSelfAdjoint (φ Q) := (specProj_selfAdjoint _ _).map φ
  have hqq : φ Q * φ Q = φ Q := by rw [← map_mul, show Q * Q = Q from specProj_idem _ _]
  have hoff : ‖(1 - φ P) * φ Q‖ ≤ Real.exp (-(eta lam B) * n) := by
    have h := (hφ ((1 - P) * Q)).trans (hwin (5 * lam / 2) (16 * lam) (by linarith)).1
    rwa [map_mul, map_sub, map_one] at h
  have hconf (u : ℝ) (hu : 0 ≤ u) :
      (tr ((1 - φ Q) * ω u)).re ≤ 3 * Real.exp (-(kappa0 lam B) * n) := by
    have he := hmarg u hu (1 - Q)
    rw [map_sub, map_one, hevol u hu] at he
    rw [he]
    have h := prop_4_1_of_window H₀ V hH₀ hV n hn₁ B lam ε β hlam (tq_finrank_le n)
      hβ (Φ u) (hΦpos u hu) (hΦtr u hu) (hΦgibbs u hu) (ρbar 0) hρbar hsupp
      (hwin (lam / 2) (3 * lam / 2) (by linarith)).2
    exact h.2.1.trans h.2.2
  have hdt (u : ℝ) (μ : ι) : (D * φ (T u μ) - φ (T u μ) * D) * φ P = 0 := by
    unfold P lam
    rw [tq_cut]
    exact dec_amp_local C E φ Δ r hinc s d₀ hs hd₀ hsound hdist hn A hA (ST u μ)
      (hT u μ).2 (T u μ) (hT u μ).1
  have htr (u : ℝ) : ∑ μ, star (φ (S u μ)) * φ (T u μ) = 0 := by
    have h := congrArg φ (htrace u)
    simp only [map_sum, map_mul, map_star, map_zero] at h
    exact h
  have hr : ∀ᵐ u ∂MeasureTheory.volume, 0 ≤ u → |γ u| ≤ K₀ * n ^ α₀ ∧
      ∑ μ, ‖φ (T u μ)‖ * ‖φ (S u μ)‖ ≤ K₀ * n ^ α₀ := by
    filter_upwards [hrate] with u h hu
    exact ⟨(h hu).1, le_trans (Finset.sum_le_sum fun μ _ =>
      mul_le_mul (hφ _) (hφ _) (norm_nonneg _) (norm_nonneg _)) (h hu).2⟩
  have hb : ‖φ V‖ ≤ lam / 4 * n :=
    (hφ V).trans (hVn.trans (mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg _)))
  simp only [map_add] at hint hmaster
  exact dec_joint_bound (φ H₀) (φ V) D (φ P) (φ Q) hq hqq n hn₁ B lam K₀ α₀ hB hlam hK₀
    hb hD hc hdv γ (fun u μ => φ (T u μ)) (fun u μ => φ (S u μ)) hdt htr hr ω hω hint
    hmaster hsize hoff hconf t ht₀ ht

end PassiveMemory
