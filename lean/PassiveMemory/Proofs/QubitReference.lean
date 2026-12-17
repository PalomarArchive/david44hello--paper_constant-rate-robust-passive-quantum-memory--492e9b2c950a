-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Proofs.JointStorage

/-! # Passive storage for every test on the code and a finite reference register -/

@[expose] public section
namespace PassiveMemory

open scoped TensorProduct
open ContinuousLinearMap

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem thm_1_1_qubits_ref_proof {n mX mZ : ℕ} (C : CSSCode n mX mZ) (E : C.MinWeightReps) (Δ r : ℕ)
    (hinc : C.IncidenceLe Δ) (s d₀ : ℝ) (hs : 0 < s) (hd₀ : 0 < d₀) (hsound : C.Sound s)
    (hdist : C.DistAtLeast (d₀ * n)) (hn : 10 * ((r : ℝ) * Δ / s + r) / d₀ < n)
    (_hBn : max 1 ((r : ℝ) * Δ) ≤ s * d₀ / 80 * n)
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
      Real.exp (-(kappa0 (s * d₀ / 80) (max 1 ((r : ℝ) * Δ)) / 8) * n) := by
  have hφ (X : Qubits n →L[ℂ] Qubits n) : ‖dec_embed R n X‖ ≤ ‖X‖ := norm_rTensor_le R X
  exact dec_thm_1_1_qubits_ref C E (dec_embed R n) hφ Δ r hinc s d₀ hs hd₀ hsound hdist hn
    v Sv hv hV ε β K₀ α₀ hK₀ hVn hε hβ γ T S ST hT htrace hrate Φ hΦpos hΦtr hΦgibbs ρbar
    hρbar hsupp hevol ω hω hmarg A hA hA₁ hint hmaster hsize t ht₀ ht

theorem thm_1_2_c_qubits_ref_proof {n mX mZ : ℕ} (C : CSSCode n mX mZ) (E : C.MinWeightReps) (Δ r : ℕ)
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
      (4 + 2 * ε * n) * Real.exp (-(eta (s * d₀ / 80) (max 1 ((r : ℝ) * Δ)) * n / 2)) := by
  have hφ (X : Qubits n →L[ℂ] Qubits n) : ‖dec_embed R n X‖ ≤ ‖X‖ := norm_rTensor_le R X
  exact dec_thm_1_2_c_qubits_ref C E (dec_embed R n) hφ Δ r hinc s d₀ hs hd₀ hsound hdist hn
    v Sv hv hV ε hVn hε A hA hA₁ ω₀ hω₀ hsupp t ht

end PassiveMemory
