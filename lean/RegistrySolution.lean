/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import PassiveMemory

/-!
# Solution Module for `PassiveMemoryTarget`

Complete proof of `PassiveMemoryTarget.passive_quantum_memory_theorems` from the
`PassiveMemory` library (zero custom axioms, zero open proofs).
-/

@[expose] public section

namespace PassiveMemoryTarget

open Matrix
open scoped BigOperators InnerProductSpace TensorProduct

theorem passive_quantum_memory_theorems :
    let Qubits : ℕ → Type := fun n => EuclideanSpace ℂ (Fin n → ZMod 2)
    let Syn : ℕ → ℕ → Type := fun mX mZ => (Fin mZ → ZMod 2) × (Fin mX → ZMod 2)
    let specProj : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
        [FiniteDimensional ℂ E] [CompleteSpace E], (E →L[ℂ] E) → ℝ → (E →L[ℂ] E) :=
      fun A t => cfc (fun x : ℝ => if x ≤ t then (1 : ℝ) else 0) A
    let tr : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
        [FiniteDimensional ℂ E], (E →L[ℂ] E) → ℂ :=
      fun {E} _ _ _ A => LinearMap.trace ℂ E (A : E →ₗ[ℂ] E)
    let gibbsState : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
        [FiniteDimensional ℂ E] [CompleteSpace E], ℝ → (E →L[ℂ] E) → (E →L[ℂ] E) :=
      fun β H => let W := cfc (fun x : ℝ => Real.exp (-β * x)) H; (tr W)⁻¹ • W
    let isDensity : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
        [FiniteDimensional ℂ E] [CompleteSpace E], (E →L[ℂ] E) → Prop :=
      fun ρ => ρ.IsPositive ∧ tr ρ = 1
    let hasBandwidth : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
        [FiniteDimensional ℂ E] [CompleteSpace E], (E →L[ℂ] E) → (E →L[ℂ] E) → ℝ → Prop :=
      fun H₀ A B => ∀ t : ℝ, (1 - specProj H₀ (t + B)) * A * specProj H₀ t = 0
    let eta : ℝ → ℝ → ℝ := fun lam B => lam * Real.log 2 / (2 * B)
    let kappa0 : ℝ → ℝ → ℝ := fun lam B => min (eta lam B) (Real.log 2)
    let lindbladLocal : ∀ {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
        [FiniteDimensional ℂ E] [CompleteSpace E] [Fintype ι],
        ℝ → (E →L[ℂ] E) → (ι → E →L[ℂ] E) → (ι → E →L[ℂ] E) → (E →L[ℂ] E) → (E →L[ℂ] E) :=
      fun γ H T S ρ => (-(Complex.I * γ)) • (H * ρ - ρ * H) + ∑ μ, T μ * ρ * star (S μ)
    let heis : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
        [FiniteDimensional ℂ E] [CompleteSpace E], (E →L[ℂ] E) → (E →L[ℂ] E) → ℝ → (E →L[ℂ] E) :=
      fun H S t => NormedSpace.exp ((t * Complex.I) • H) * S * NormedSpace.exp ((-(t * Complex.I)) • H)
    let hw : ∀ {m : ℕ}, (Fin m → ZMod 2) → ℕ :=
      fun x => (Finset.univ.filter fun i => x i ≠ 0).card
    let pauliWt : ∀ {n : ℕ}, (Fin n → ZMod 2) → (Fin n → ZMod 2) → ℕ :=
      fun x z => (Finset.univ.filter fun i => x i ≠ 0 ∨ z i ≠ 0).card
    let distAtLeast : ∀ {n mX mZ : ℕ}, Matrix (Fin mX) (Fin n) (ZMod 2) →
        Matrix (Fin mZ) (Fin n) (ZMod 2) → ℝ → Prop :=
      fun HX HZ d => ∀ x z, HZ *ᵥ x = 0 → HX *ᵥ z = 0 →
        ¬ (x ∈ Submodule.span (ZMod 2) (Set.range HX) ∧ z ∈ Submodule.span (ZMod 2) (Set.range HZ)) →
        d ≤ (pauliWt x z : ℝ)
    let incLe : ∀ {n mX mZ : ℕ}, Matrix (Fin mX) (Fin n) (ZMod 2) →
        Matrix (Fin mZ) (Fin n) (ZMod 2) → ℕ → Prop :=
      fun HX HZ Δ => ∀ i, (Finset.univ.filter fun a => HX a i ≠ 0).card +
        (Finset.univ.filter fun b => HZ b i ≠ 0).card ≤ Δ
    let sound : ∀ {n mX mZ : ℕ}, Matrix (Fin mX) (Fin n) (ZMod 2) →
        Matrix (Fin mZ) (Fin n) (ZMod 2) → ℝ → Prop :=
      fun HX HZ s => ∀ x₀ z₀, ∃ x z, HZ *ᵥ x = HZ *ᵥ x₀ ∧ HX *ᵥ z = HX *ᵥ z₀ ∧
        (pauliWt x z : ℝ) ≤ ((hw (HZ *ᵥ x₀) + hw (HX *ᵥ z₀) : ℕ) : ℝ) / s
    let normSound : ∀ {m n : ℕ}, Matrix (Fin m) (Fin n) (ZMod 2) → ℝ → Prop :=
      fun {m n} M ρ => ∀ u, ρ * ((sInf {r : ℕ | ∃ y, M *ᵥ y = 0 ∧ hw (u - y) = r} : ℕ) : ℝ) / (n : ℝ) ≤ (hw (M *ᵥ u) : ℝ) / (m : ℝ)
    let pauli : ∀ {n : ℕ}, (Fin n → ZMod 2) → (Fin n → ZMod 2) → (Qubits n →L[ℂ] Qubits n) :=
      fun x z => Matrix.toEuclideanCLM (𝕜 := ℂ)
        (fun y' y => if y' = y + x then (if z ⬝ᵥ y = 0 then (1 : ℂ) else -1) else 0)
    let supportedOn : ∀ {n : ℕ}, (Qubits n →L[ℂ] Qubits n) → Finset (Fin n) → Prop :=
      fun T S => ∀ i, i ∉ S → Commute T (pauli (Pi.single i 1) 0) ∧ Commute T (pauli 0 (Pi.single i 1))
    let checkHam : ∀ {n mX mZ : ℕ}, Matrix (Fin mX) (Fin n) (ZMod 2) →
        Matrix (Fin mZ) (Fin n) (ZMod 2) → (Qubits n →L[ℂ] Qubits n) :=
      fun HX HZ => (∑ a, (1 / 2 : ℂ) • (1 - pauli (HX a) 0)) + ∑ b, (1 / 2 : ℂ) • (1 - pauli 0 (HZ b))
    let feasible : ∀ {n mX mZ : ℕ}, Matrix (Fin mX) (Fin n) (ZMod 2) →
        Matrix (Fin mZ) (Fin n) (ZMod 2) → Finset (Syn mX mZ) :=
      fun {n _ _} HX HZ => Finset.univ.image fun p : (Fin n → ZMod 2) × (Fin n → ZMod 2) => (HZ *ᵥ p.1, HX *ᵥ p.2)
    let isMinWeightReps : ∀ {n mX mZ : ℕ}, Matrix (Fin mX) (Fin n) (ZMod 2) →
        Matrix (Fin mZ) (Fin n) (ZMod 2) → (Syn mX mZ → (Fin n → ZMod 2) × (Fin n → ZMod 2)) → Prop :=
      fun HX HZ rep =>
        (∀ j ∈ feasible HX HZ, (HZ *ᵥ (rep j).1, HX *ᵥ (rep j).2) = j) ∧
        (∀ j ∈ feasible HX HZ, ∀ x z, (HZ *ᵥ x, HX *ᵥ z) = j → pauliWt (rep j).1 (rep j).2 ≤ pauliWt x z) ∧
        rep 0 = 0
    let decObsRef : ∀ {n mX mZ : ℕ}, Matrix (Fin mX) (Fin n) (ZMod 2) →
        Matrix (Fin mZ) (Fin n) (ZMod 2) → (Syn mX mZ → (Fin n → ZMod 2) × (Fin n → ZMod 2)) →
        ∀ (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R],
        ((Qubits n ⊗[ℂ] R) →L[ℂ] (Qubits n ⊗[ℂ] R)) → ((Qubits n ⊗[ℂ] R) →L[ℂ] (Qubits n ⊗[ℂ] R)) :=
      fun {n _ _} HX HZ rep R _ _ _ A =>
        letI : CompleteSpace (Qubits n ⊗[ℂ] R) := FiniteDimensional.complete ℂ _
        ∑ j ∈ feasible HX HZ, (pauli (rep j).1 (rep j).2).rTensor R * A *
          star ((pauli (rep j).1 (rep j).2).rTensor R)
    -- (1) Prop. 2.1, §2.2, and Lem. 2.3
    (((∀ {n mX mZ : ℕ} (HX : Matrix (Fin mX) (Fin n) (ZMod 2)) (HZ : Matrix (Fin mZ) (Fin n) (ZMod 2)),
        HX * HZᵀ = 0 → ∀ (w Δ : ℕ) (R₀ : ℝ), 0 < w →
        ((∀ a, hw (HX a) ≤ w) ∧ ∀ b, hw (HZ b) ≤ w) → incLe HX HZ Δ →
        R₀ * n ≤ (n - HX.rank - HZ.rank : ℕ) → distAtLeast HX HZ 2 →
        ((∀ a, HX a ≠ 0) ∧ ∀ b, HZ b ≠ 0) → R₀ * n / w ≤ mX ∧ R₀ * n / w ≤ mZ ∧ mX + mZ ≤ Δ * n) ∧
      (∀ {n mX mZ : ℕ} (HX : Matrix (Fin mX) (Fin n) (ZMod 2)) (HZ : Matrix (Fin mZ) (Fin n) (ZMod 2)),
        HX * HZᵀ = 0 → ∀ (ρ cm : ℝ), 0 < ρ → 0 < cm → 0 < n → cm * n ≤ mX → cm * n ≤ mZ →
        normSound HX ρ → normSound HZ ρ → sound HX HZ (ρ * cm)) ∧
      (∀ {n mX mZ : ℕ} (HX : Matrix (Fin mX) (Fin n) (ZMod 2)) (HZ : Matrix (Fin mZ) (Fin n) (ZMod 2)),
        HX * HZᵀ = 0 → ∀ (w Δ : ℕ) (R₀ ρ : ℝ), 0 < w → 0 < R₀ → 0 < ρ → 0 < n →
        ((∀ a, hw (HX a) ≤ w) ∧ ∀ b, hw (HZ b) ≤ w) → incLe HX HZ Δ →
        R₀ * n ≤ (n - HX.rank - HZ.rank : ℕ) → distAtLeast HX HZ 2 →
        ((∀ a, HX a ≠ 0) ∧ ∀ b, HZ b ≠ 0) → normSound HX ρ → normSound HZ ρ → sound HX HZ (ρ * R₀ / w))) ∧
     ((∀ {n mX mZ : ℕ} (HX : Matrix (Fin mX) (Fin n) (ZMod 2)) (HZ : Matrix (Fin mZ) (Fin n) (ZMod 2)),
        HX * HZᵀ = 0 → ∃ rep, isMinWeightReps HX HZ rep) ∧
      (∀ {n mX mZ : ℕ} (HX : Matrix (Fin mX) (Fin n) (ZMod 2)) (HZ : Matrix (Fin mZ) (Fin n) (ZMod 2)),
        HX * HZᵀ = 0 → ∀ rep, isMinWeightReps HX HZ rep →
        ∀ (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
          (A : (Qubits n ⊗[ℂ] R) →L[ℂ] (Qubits n ⊗[ℂ] R)),
          (specProj (checkHam HX HZ) 0).rTensor R * A * (specProj (checkHam HX HZ) 0).rTensor R = A → ‖A‖ ≤ 1 →
          ‖decObsRef HX HZ rep R A‖ ≤ 1 ∧
            decObsRef HX HZ rep R A * (checkHam HX HZ).rTensor R = (checkHam HX HZ).rTensor R * decObsRef HX HZ rep R A) ∧
      (∀ {n mX mZ : ℕ} (HX : Matrix (Fin mX) (Fin n) (ZMod 2)) (HZ : Matrix (Fin mZ) (Fin n) (ZMod 2)),
        HX * HZᵀ = 0 → ∀ (Δ : ℕ), incLe HX HZ Δ → ∀ (S : Finset (Fin n)) (T : Qubits n →L[ℂ] Qubits n),
          supportedOn T S → ∀ (B : ℝ), (S.card : ℝ) * Δ ≤ B →
          hasBandwidth (checkHam HX HZ) T B ∧ hasBandwidth (checkHam HX HZ) (star T) B) ∧
      (∀ {n mX mZ : ℕ} (HX : Matrix (Fin mX) (Fin n) (ZMod 2)) (HZ : Matrix (Fin mZ) (Fin n) (ZMod 2)),
        HX * HZᵀ = 0 → ∀ rep, isMinWeightReps HX HZ rep → ∀ (Δ r : ℕ), incLe HX HZ Δ →
        ∀ (s d₀ : ℝ), 0 < s → 0 < d₀ → sound HX HZ s → distAtLeast HX HZ (d₀ * n) →
        10 * ((r : ℝ) * Δ / s + r) / d₀ < n →
        ∀ (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
          (A : (Qubits n ⊗[ℂ] R) →L[ℂ] (Qubits n ⊗[ℂ] R)),
          (specProj (checkHam HX HZ) 0).rTensor R * A * (specProj (checkHam HX HZ) 0).rTensor R = A →
          ∀ (S : Finset (Fin n)), S.card ≤ r → ∀ (T : Qubits n →L[ℂ] Qubits n), supportedOn T S →
          (decObsRef HX HZ rep R A * T.rTensor R - T.rTensor R * decObsRef HX HZ rep R A) *
            (specProj (checkHam HX HZ) (s * d₀ / 5 * n)).rTensor R = 0))) ∧
    -- (2) Lems. 3.1, 3.2 (abstract, reference, qubits), Prop. 4.1, Lem. 4.2, Lem. 5.1(a)-(c)
    (((∀ (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]
          [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] [CompleteSpace F]
          (A₁ : E →L[ℂ] E) (A₂ : F →L[ℂ] F), IsSelfAdjoint A₁ → IsSelfAdjoint A₂ →
        ∀ (u v : ℝ), v < u → (∀ x : E, u * ‖x‖ ^ 2 ≤ RCLike.re ⟪A₁ x, x⟫_ℂ) →
        (∀ y : F, RCLike.re ⟪A₂ y, y⟫_ℂ ≤ v * ‖y‖ ^ 2) → ∀ (Y : F →L[ℂ] E),
        (∃! X : F →L[ℂ] E, A₁ ∘L X - X ∘L A₂ = Y) ∧
          ∀ X : F →L[ℂ] E, A₁ ∘L X - X ∘L A₂ = Y → ‖X‖ ≤ ‖Y‖ / (u - v)) ∧
      (∀ (E R : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]
          [NormedAddCommGroup R] [InnerProductSpace ℂ R] (H₀ V : E →L[ℂ] E),
        IsSelfAdjoint H₀ → IsSelfAdjoint V → ∀ (n : ℕ), 1 ≤ n →
        ∀ (B lam ε : ℝ), 0 < B → 0 < lam → ‖V‖ ≤ ε * n → ε ≤ lam / 4 → hasBandwidth H₀ V B →
        ∀ (a b : ℝ), lam ≤ b - a →
        ‖(1 - specProj H₀ (b * n)) * specProj (H₀ + V) (a * n)‖ ≤ Real.exp (-(eta lam B) * n) ∧
        ‖(1 - specProj (H₀ + V) (b * n)) * specProj H₀ (a * n)‖ ≤ Real.exp (-(eta lam B) * n) ∧
        ‖(1 - (specProj H₀ (b * n)).rTensor R) * (specProj (H₀ + V) (a * n)).rTensor R‖ ≤ Real.exp (-(eta lam B) * n) ∧
        ‖(1 - (specProj (H₀ + V) (b * n)).rTensor R) * (specProj H₀ (a * n)).rTensor R‖ ≤ Real.exp (-(eta lam B) * n)) ∧
      (∀ {n mX mZ : ℕ} (HX : Matrix (Fin mX) (Fin n) (ZMod 2)) (HZ : Matrix (Fin mZ) (Fin n) (ZMod 2)),
        HX * HZᵀ = 0 → ∀ (Δ r : ℕ), incLe HX HZ Δ →
        ∀ (ι : Type) [Fintype ι] (v : ι → Qubits n →L[ℂ] Qubits n) (S : ι → Finset (Fin n)),
        (∀ j, supportedOn (v j) (S j) ∧ (S j).card ≤ r) → IsSelfAdjoint (∑ j, v j) → 1 ≤ n →
        ∀ (lam ε : ℝ), 0 < lam → ‖∑ j, v j‖ ≤ ε * n → ε ≤ lam / 4 → ∀ (a b : ℝ), lam ≤ b - a →
        ‖(1 - specProj (checkHam HX HZ) (b * n)) * specProj (checkHam HX HZ + ∑ j, v j) (a * n)‖ ≤
          Real.exp (-(eta lam (max 1 ((r : ℝ) * Δ))) * n) ∧
        ‖(1 - specProj (checkHam HX HZ + ∑ j, v j) (b * n)) * specProj (checkHam HX HZ) (a * n)‖ ≤
          Real.exp (-(eta lam (max 1 ((r : ℝ) * Δ))) * n))) ∧
     ((∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]
          (H₀ V : E →L[ℂ] E), IsSelfAdjoint H₀ → IsSelfAdjoint V → ∀ (n : ℕ), 1 ≤ n →
        ∀ (B lam ε β : ℝ), 0 < B → 0 < lam → ‖V‖ ≤ ε * n → ε ≤ lam / 4 → hasBandwidth H₀ V B →
        Module.finrank ℂ E ≤ 2 ^ n → 2 * Real.log 2 / lam ≤ β →
        ∀ (Φ : (E →L[ℂ] E) →ₗ[ℂ] (E →L[ℂ] E)),
          (∀ A : E →L[ℂ] E, A.IsPositive → (Φ A).IsPositive) → (∀ A : E →L[ℂ] E, tr (Φ A) = tr A) →
          Φ (gibbsState β (H₀ + V)) = gibbsState β (H₀ + V) →
        ∀ (ρ₀ : E →L[ℂ] E), isDensity ρ₀ → specProj H₀ (lam / 2 * n) * ρ₀ * specProj H₀ (lam / 2 * n) = ρ₀ →
        (tr ((1 - specProj (H₀ + V) (5 * lam / 2 * n)) * Φ ρ₀)).im = 0 ∧
        (tr ((1 - specProj (H₀ + V) (5 * lam / 2 * n)) * Φ ρ₀)).re ≤
          2 * Real.exp (-(eta lam B) * n) + Real.exp ((Real.log 2 - β * lam) * n) ∧
        2 * Real.exp (-(eta lam B) * n) + Real.exp ((Real.log 2 - β * lam) * n) ≤
          3 * Real.exp (-(kappa0 lam B) * n)) ∧
      (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]
          (Q D : E →L[ℂ] E), IsSelfAdjoint Q → Q * Q = Q → ∀ (ρ M : ℝ → E →L[ℂ] E) (n : ℕ) (κ₀ p : ℝ),
        0 < κ₀ → 0 < p → (∀ t, 0 ≤ t → isDensity (ρ t)) →
        (∀ t, 0 ≤ t → (tr ((1 - Q) * ρ t)).re ≤ 3 * Real.exp (-κ₀ * n)) →
        (∀ᵐ t ∂MeasureTheory.volume, 0 ≤ t → ‖M t‖ ≤ p ∧ ‖M t * Q‖ ≤ p * Real.exp (-κ₀ * n / 2)) →
        (∀ t, 0 ≤ t → IntervalIntegrable (fun s => tr (M s * ρ s)) MeasureTheory.volume 0 t) →
        (∀ t, 0 ≤ t → tr (D * ρ t) - tr (D * ρ 0) = ∫ s in (0 : ℝ)..t, tr (M s * ρ s)) →
        (1 + Real.sqrt 3) * p ≤ Real.exp (κ₀ * n / 4) →
        ∀ (t : ℝ), 0 ≤ t → t ≤ Real.exp (κ₀ / 8 * n) → ‖tr (D * (ρ t - ρ 0))‖ ≤ Real.exp (-(κ₀ / 8) * n)) ∧
      (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]
          (H₀ V S₁ S₂ D : E →L[ℂ] E), IsSelfAdjoint H₀ → IsSelfAdjoint V → ∀ (n : ℕ), 1 ≤ n →
        ∀ (B lam ε : ℝ), 0 < B → 0 < lam → B ≤ lam * n → ‖V‖ ≤ ε * n → ε ≤ lam / 4 →
        hasBandwidth H₀ V B → hasBandwidth H₀ S₁ B → ‖S₁‖ ≤ 1 → hasBandwidth H₀ S₂ B → ‖S₂‖ ≤ 1 →
        (∀ (t j : ℝ), 0 ≤ j →
          ‖(1 - specProj (H₀ + V) ((j + 3) * lam * n)) * heis (H₀ + V) S₁ t *
            specProj (H₀ + V) (j * lam * n)‖ ≤ 2 * Real.exp (-(eta lam B) * n)) ∧
        (‖D‖ ≤ 1 → D * H₀ = H₀ * D → (D * V - V * D) * specProj H₀ (16 * lam * n) = 0 →
         (D * S₁ - S₁ * D) * specProj H₀ (16 * lam * n) = 0 →
         (∀ (t j : ℝ), 0 ≤ j → j ≤ 12 →
           ‖(D * heis (H₀ + V) S₁ t - heis (H₀ + V) S₁ t * D) * specProj (H₀ + V) (j * lam * n)‖ ≤
             (6 + 4 * ε * n * |t|) * Real.exp (-(eta lam B) * n)) ∧
         ((D * S₂ - S₂ * D) * specProj H₀ (16 * lam * n) = 0 → ∀ (t₁ t₂ j : ℝ), 0 ≤ j → j ≤ 9 →
           ‖(D * (heis (H₀ + V) S₁ t₁ * heis (H₀ + V) S₂ t₂) -
               (heis (H₀ + V) S₁ t₁ * heis (H₀ + V) S₂ t₂) * D) * specProj (H₀ + V) (j * lam * n)‖ ≤
             (16 + 4 * ε * n * (|t₁| + |t₂|)) * Real.exp (-(eta lam B) * n)))))) ∧
    -- (3) Main Storage Theorems: Thms. 1.1 & 1.2(c) (abstract, on n qubits with reference system R, & n₀)
    ((∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]
        (H₀ V D : E →L[ℂ] E), IsSelfAdjoint H₀ → IsSelfAdjoint V → ∀ (n : ℕ), 1 ≤ n →
      ∀ (B lam ε β K₀ α₀ : ℝ), 0 < B → 0 < lam → 0 < K₀ → ‖V‖ ≤ ε * n → ε ≤ lam / 4 →
      hasBandwidth H₀ V B → Module.finrank ℂ E ≤ 2 ^ n → 2 * Real.log 2 / lam ≤ β →
      ‖D‖ ≤ 1 → D * H₀ = H₀ * D → (D * V - V * D) * specProj H₀ (16 * lam * n) = 0 →
      ∀ (ι : Type) [Fintype ι] (γ : ℝ → ℝ) (T S : ℝ → ι → E →L[ℂ] E),
      (∀ s μ, (D * T s μ - T s μ * D) * specProj H₀ (16 * lam * n) = 0) →
      (∀ s, ∑ μ, star (S s μ) * T s μ = 0) →
      (∀ᵐ s ∂MeasureTheory.volume, 0 ≤ s → |γ s| ≤ K₀ * n ^ α₀ ∧ ∑ μ, ‖T s μ‖ * ‖S s μ‖ ≤ K₀ * n ^ α₀) →
      ∀ (Φ : ℝ → (E →L[ℂ] E) →ₗ[ℂ] (E →L[ℂ] E)),
      (∀ t, 0 ≤ t → ∀ A : E →L[ℂ] E, A.IsPositive → (Φ t A).IsPositive) →
      (∀ t, 0 ≤ t → ∀ A : E →L[ℂ] E, tr (Φ t A) = tr A) →
      (∀ t, 0 ≤ t → Φ t (gibbsState β (H₀ + V)) = gibbsState β (H₀ + V)) →
      ∀ (ρ₀ : E →L[ℂ] E), isDensity ρ₀ → specProj H₀ (lam / 2 * n) * ρ₀ * specProj H₀ (lam / 2 * n) = ρ₀ →
      (∀ t, 0 ≤ t → IntervalIntegrable (fun s => tr (D * lindbladLocal (γ s) (H₀ + V) (T s) (S s) (Φ s ρ₀))) MeasureTheory.volume 0 t) →
      (∀ t, 0 ≤ t → tr (D * Φ t ρ₀) - tr (D * ρ₀) = ∫ s in (0 : ℝ)..t, tr (D * lindbladLocal (γ s) (H₀ + V) (T s) (S s) (Φ s ρ₀))) →
      (1 + Real.sqrt 3) * (2 * K₀ * n ^ α₀ * (1 + lam / 4 * n)) ≤ Real.exp (kappa0 lam B * n / 4) →
      ∀ (t : ℝ), 0 ≤ t → t ≤ Real.exp (kappa0 lam B / 8 * n) → ‖tr (D * (Φ t ρ₀ - ρ₀))‖ ≤ Real.exp (-(kappa0 lam B / 8) * n)) ∧
     (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]
        (H₀ V D : E →L[ℂ] E), IsSelfAdjoint H₀ → IsSelfAdjoint V → ∀ (n : ℕ), 1 ≤ n →
      ∀ (B lam ε : ℝ), 0 < B → 0 < lam → ‖V‖ ≤ ε * n → ε ≤ lam / 4 → hasBandwidth H₀ V B →
      ‖D‖ ≤ 1 → D * H₀ = H₀ * D → (D * V - V * D) * specProj H₀ (16 * lam * n) = 0 →
      ∀ (ρ₀ : E →L[ℂ] E), isDensity ρ₀ → specProj H₀ (lam / 2 * n) * ρ₀ * specProj H₀ (lam / 2 * n) = ρ₀ →
      ∀ (t : ℝ), |t| ≤ Real.exp (eta lam B * n / 2) →
      ‖tr (D * (NormedSpace.exp ((-(t * Complex.I)) • (H₀ + V)) * ρ₀ * NormedSpace.exp ((t * Complex.I) • (H₀ + V)) - ρ₀))‖ ≤
        (4 + 2 * ε * n) * Real.exp (-(eta lam B * n / 2))) ∧
     (∀ {n mX mZ : ℕ} (HX : Matrix (Fin mX) (Fin n) (ZMod 2)) (HZ : Matrix (Fin mZ) (Fin n) (ZMod 2)),
      HX * HZᵀ = 0 → ∀ rep, isMinWeightReps HX HZ rep → ∀ (Δ r : ℕ), incLe HX HZ Δ →
      ∀ (s d₀ : ℝ), 0 < s → 0 < d₀ → sound HX HZ s → distAtLeast HX HZ (d₀ * n) →
      10 * ((r : ℝ) * Δ / s + r) / d₀ < n → max 1 ((r : ℝ) * Δ) ≤ s * d₀ / 80 * n →
      ∀ (κ : Type) [Fintype κ] (v : κ → Qubits n →L[ℂ] Qubits n) (Sv : κ → Finset (Fin n)),
      (∀ j, supportedOn (v j) (Sv j) ∧ (Sv j).card ≤ r) → IsSelfAdjoint (∑ j, v j) →
      ∀ (ε β K₀ α₀ : ℝ), 0 < K₀ → ‖∑ j, v j‖ ≤ ε * n → ε ≤ s * d₀ / 80 / 4 → 2 * Real.log 2 / (s * d₀ / 80) ≤ β →
      ∀ (ι : Type) [Fintype ι] (γ : ℝ → ℝ) (T S : ℝ → ι → Qubits n →L[ℂ] Qubits n) (ST : ℝ → ι → Finset (Fin n)),
      (∀ u μ, supportedOn (T u μ) (ST u μ) ∧ (ST u μ).card ≤ r) → (∀ u, ∑ μ, star (S u μ) * T u μ = 0) →
      (∀ᵐ u ∂MeasureTheory.volume, 0 ≤ u → |γ u| ≤ K₀ * n ^ α₀ ∧ ∑ μ, ‖T u μ‖ * ‖S u μ‖ ≤ K₀ * n ^ α₀) →
      ∀ (Φ : ℝ → (Qubits n →L[ℂ] Qubits n) →ₗ[ℂ] (Qubits n →L[ℂ] Qubits n)),
      (∀ t, 0 ≤ t → ∀ X, X.IsPositive → (Φ t X).IsPositive) → (∀ t, 0 ≤ t → ∀ X, tr (Φ t X) = tr X) →
      (∀ t, 0 ≤ t → Φ t (gibbsState β (checkHam HX HZ + ∑ j, v j)) = gibbsState β (checkHam HX HZ + ∑ j, v j)) →
      ∀ (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R],
      letI : CompleteSpace (Qubits n ⊗[ℂ] R) := FiniteDimensional.complete ℂ _
      ∀ (ρbar : ℝ → Qubits n →L[ℂ] Qubits n), isDensity (ρbar 0) →
      specProj (checkHam HX HZ) (s * d₀ / 80 / 2 * n) * ρbar 0 * specProj (checkHam HX HZ) (s * d₀ / 80 / 2 * n) = ρbar 0 →
      (∀ t, 0 ≤ t → ρbar t = Φ t (ρbar 0)) → ∀ (ω : ℝ → (Qubits n ⊗[ℂ] R) →L[ℂ] (Qubits n ⊗[ℂ] R)),
      (∀ t, 0 ≤ t → isDensity (ω t)) → (∀ t, 0 ≤ t → ∀ X : Qubits n →L[ℂ] Qubits n, tr (X.rTensor R * ω t) = tr (X * ρbar t)) →
      ∀ (A : (Qubits n ⊗[ℂ] R) →L[ℂ] (Qubits n ⊗[ℂ] R)),
      (specProj (checkHam HX HZ) 0).rTensor R * A * (specProj (checkHam HX HZ) 0).rTensor R = A → ‖A‖ ≤ 1 →
      (∀ t, 0 ≤ t → IntervalIntegrable (fun u => tr (decObsRef HX HZ rep R A *
        lindbladLocal (γ u) ((checkHam HX HZ + ∑ j, v j).rTensor R) (fun μ => (T u μ).rTensor R)
          (fun μ => (S u μ).rTensor R) (ω u))) MeasureTheory.volume 0 t) →
      (∀ t, 0 ≤ t → tr (decObsRef HX HZ rep R A * ω t) - tr (decObsRef HX HZ rep R A * ω 0) =
        ∫ u in (0 : ℝ)..t, tr (decObsRef HX HZ rep R A *
          lindbladLocal (γ u) ((checkHam HX HZ + ∑ j, v j).rTensor R) (fun μ => (T u μ).rTensor R)
            (fun μ => (S u μ).rTensor R) (ω u))) →
      (1 + Real.sqrt 3) * (2 * K₀ * n ^ α₀ * (1 + s * d₀ / 80 / 4 * n)) ≤
        Real.exp (kappa0 (s * d₀ / 80) (max 1 ((r : ℝ) * Δ)) * n / 4) →
      ∀ (t : ℝ), 0 ≤ t → t ≤ Real.exp (kappa0 (s * d₀ / 80) (max 1 ((r : ℝ) * Δ)) / 8 * n) →
      ‖tr (decObsRef HX HZ rep R A * (ω t - ω 0))‖ ≤
        Real.exp (-(kappa0 (s * d₀ / 80) (max 1 ((r : ℝ) * Δ)) / 8) * n)) ∧
     (∀ {n mX mZ : ℕ} (HX : Matrix (Fin mX) (Fin n) (ZMod 2)) (HZ : Matrix (Fin mZ) (Fin n) (ZMod 2)),
      HX * HZᵀ = 0 → ∀ rep, isMinWeightReps HX HZ rep → ∀ (Δ r : ℕ), incLe HX HZ Δ →
      ∀ (s d₀ : ℝ), 0 < s → 0 < d₀ → sound HX HZ s → distAtLeast HX HZ (d₀ * n) →
      10 * ((r : ℝ) * Δ / s + r) / d₀ < n →
      ∀ (κ : Type) [Fintype κ] (v : κ → Qubits n →L[ℂ] Qubits n) (Sv : κ → Finset (Fin n)),
      (∀ j, supportedOn (v j) (Sv j) ∧ (Sv j).card ≤ r) → IsSelfAdjoint (∑ j, v j) →
      ∀ (ε : ℝ), ‖∑ j, v j‖ ≤ ε * n → ε ≤ s * d₀ / 80 / 4 →
      ∀ (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R],
      letI : CompleteSpace (Qubits n ⊗[ℂ] R) := FiniteDimensional.complete ℂ _
      ∀ (A : (Qubits n ⊗[ℂ] R) →L[ℂ] (Qubits n ⊗[ℂ] R)),
      (specProj (checkHam HX HZ) 0).rTensor R * A * (specProj (checkHam HX HZ) 0).rTensor R = A → ‖A‖ ≤ 1 →
      ∀ (ω₀ : (Qubits n ⊗[ℂ] R) →L[ℂ] (Qubits n ⊗[ℂ] R)), isDensity ω₀ →
      (specProj (checkHam HX HZ) (s * d₀ / 80 / 2 * n)).rTensor R * ω₀ *
        (specProj (checkHam HX HZ) (s * d₀ / 80 / 2 * n)).rTensor R = ω₀ →
      ∀ (t : ℝ), |t| ≤ Real.exp (eta (s * d₀ / 80) (max 1 ((r : ℝ) * Δ)) * n / 2) →
      ‖tr (decObsRef HX HZ rep R A *
        ((NormedSpace.exp ((-(t * Complex.I)) • (checkHam HX HZ + ∑ j, v j))).rTensor R * ω₀ *
          (NormedSpace.exp ((t * Complex.I) • (checkHam HX HZ + ∑ j, v j))).rTensor R - ω₀))‖ ≤
        (4 + 2 * ε * n) * Real.exp (-(eta (s * d₀ / 80) (max 1 ((r : ℝ) * Δ)) * n / 2))) ∧
     (∀ (K₀ α₀ κ₀ ε₀ : ℝ), 0 < K₀ → 0 < κ₀ → 0 < ε₀ → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      (1 + Real.sqrt 3) * (2 * K₀ * (n : ℝ) ^ α₀ * (1 + ε₀ * n)) ≤ Real.exp (κ₀ * n / 4))) := by
  intro Qubits Syn specProj tr gibbsState isDensity hasBandwidth eta kappa0 lindbladLocal heis
    hw pauliWt distAtLeast incLe sound normSound pauli supportedOn checkHam feasible
    isMinWeightReps decObsRef
  refine ⟨⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩, ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro n mX mZ HX HZ horth w Δ R₀ hw0 hrow hinc hk hd hz
    exact PassiveMemory.prop_2_1_counts ⟨HX, HZ, horth⟩ w Δ R₀ hw0 hrow hinc hk hd hz
  · intro n mX mZ HX HZ horth ρ cm hρ hcm hn hmX hmZ hX hZ
    exact PassiveMemory.prop_2_1_sound ⟨HX, HZ, horth⟩ ρ cm hρ hcm hn hmX hmZ hX hZ
  · intro n mX mZ HX HZ horth w Δ R₀ ρ hw0 hR₀ hρ hn hrow hinc hk hd hz hX hZ
    exact PassiveMemory.prop_2_1_sound_rate ⟨HX, HZ, horth⟩ w Δ R₀ ρ hw0 hR₀ hρ hn hrow hinc hk hd hz hX hZ
  · intro n mX mZ HX HZ horth
    obtain ⟨E⟩ := PassiveMemory.sec_2_2_reps_exist ⟨HX, HZ, horth⟩
    exact ⟨E.rep, E.rep_syndrome, E.rep_min, E.rep_zero⟩
  · intro n mX mZ HX HZ horth rep ⟨hsyn, hmin, hzero⟩ R _ _ _ A hA hA₁
    exact PassiveMemory.sec_2_2_decoded_obs_ref ⟨HX, HZ, horth⟩ ⟨rep, hsyn, hmin, hzero⟩ R A hA hA₁
  · intro n mX mZ HX HZ horth Δ hinc S T hT B hB
    exact PassiveMemory.lemma_2_3_bandwidth ⟨HX, HZ, horth⟩ Δ hinc S T hT B hB
  · intro n mX mZ HX HZ horth rep ⟨hsyn, hmin, hzero⟩ Δ r hinc s d₀ hs hd₀ hsound hdist hn R _ _ _ A hA S hS T hT
    exact PassiveMemory.lemma_2_3_commutator_ref ⟨HX, HZ, horth⟩ ⟨rep, hsyn, hmin, hzero⟩ Δ r hinc s d₀ hs hd₀ hsound hdist hn R A hA S hS T hT
  · intro E F _ _ _ _ _ _ _ _ A₁ A₂ h₁ h₂ u v huv hu hv Y
    exact PassiveMemory.lemma_3_1 A₁ A₂ h₁ h₂ u v huv hu hv Y
  · intro E R _ _ _ _ _ _ H₀ V hH₀ hV n hn B lam ε hB hlam hVn hε hband a b hab
    have h1 := PassiveMemory.lemma_3_2 H₀ V hH₀ hV n hn B lam ε hB hlam hVn hε hband a b hab
    have h2 := PassiveMemory.lemma_3_2_reference R H₀ V hH₀ hV n hn B lam ε hB hlam hVn hε hband a b hab
    exact ⟨h1.1, h1.2, h2.1, h2.2⟩
  · intro n mX mZ HX HZ horth Δ r hinc ι _ v S hv hV hn lam ε hlam hVn hε a b hab
    exact PassiveMemory.lemma_3_2_qubits ⟨HX, HZ, horth⟩ Δ r hinc v S hv hV hn lam ε hlam hVn hε a b hab
  · intro E _ _ _ _ H₀ V hH₀ hV n hn B lam ε β hB hlam hVn hε hband hdim hβ Φ hΦpos hΦtr hΦgibbs ρ₀ hρ₀ hsupp
    exact PassiveMemory.prop_4_1 H₀ V hH₀ hV n hn B lam ε β hB hlam hVn hε hband hdim hβ Φ hΦpos hΦtr hΦgibbs ρ₀ hρ₀ hsupp
  · intro E _ _ _ _ Q D hQ hQQ ρ M n κ₀ p hκ₀ hp hρ hconf hM hint hFTC hsize t ht₀ ht
    exact PassiveMemory.lemma_4_2_observable Q D hQ hQQ ρ M n κ₀ p hκ₀ hp hρ hconf hM hint hFTC hsize t ht₀ ht
  · intro E _ _ _ _ H₀ V S₁ S₂ D hH₀ hV n hn B lam ε hB hlam hBn hVn hε hband hS₁band hS₁ hS₂band hS₂
    refine ⟨fun t j hj => PassiveMemory.lemma_5_1_a H₀ V S₁ hH₀ hV n hn B lam ε hB hlam hBn hVn hε hband hS₁band hS₁ t j hj, ?_⟩
    intro hD hDH₀ hDV hDS₁
    exact ⟨fun t j hj₀ hj => PassiveMemory.lemma_5_1_b H₀ V S₁ D hH₀ hV n hn B lam ε hB hlam hBn hVn hε hband hS₁band hS₁ hD hDH₀ hDV hDS₁ t j hj₀ hj,
      fun hDS₂ t₁ t₂ j hj₀ hj => PassiveMemory.lemma_5_1_c H₀ V S₁ S₂ D hH₀ hV n hn B lam ε hB hlam hBn hVn hε hband hS₁band hS₁ hS₂band hS₂ hD hDH₀ hDV hDS₁ hDS₂ t₁ t₂ j hj₀ hj⟩
  · intro E _ _ _ _ H₀ V D hH₀ hV n hn B lam ε β K₀ α₀ hB hlam hK₀ hVn hε hband hdim hβ hD hDH₀ hDV ι _ γ T S hDT htrace hrate Φ hΦpos hΦtr hΦgibbs ρ₀ hρ₀ hsupp hint hmaster hsize t ht₀ ht
    exact PassiveMemory.thm_1_1_abstract H₀ V D hH₀ hV n hn B lam ε β K₀ α₀ hB hlam hK₀ hVn hε hband hdim hβ hD hDH₀ hDV γ T S hDT htrace hrate Φ hΦpos hΦtr hΦgibbs ρ₀ hρ₀ hsupp hint hmaster hsize t ht₀ ht
  · intro E _ _ _ _ H₀ V D hH₀ hV n hn B lam ε hB hlam hVn hε hband hD hDH₀ hDV ρ₀ hρ₀ hsupp t ht
    exact PassiveMemory.thm_1_2_c_abstract H₀ V D hH₀ hV n hn B lam ε hB hlam hVn hε hband hD hDH₀ hDV ρ₀ hρ₀ hsupp t ht
  · intro n mX mZ HX HZ horth rep ⟨hsyn, hmin, hzero⟩ Δ r hinc s d₀ hs hd₀ hsound hdist hn hBn κ _ v Sv hv hV ε β K₀ α₀ hK₀ hVn hε hβ ι _ γ T S ST hT htrace hrate Φ hΦpos hΦtr hΦgibbs R _ _ _ ρbar hρbar hsupp hevol ω hω hmarg A hA hA₁ hint hmaster hsize t ht₀ ht
    exact PassiveMemory.thm_1_1_qubits_ref ⟨HX, HZ, horth⟩ ⟨rep, hsyn, hmin, hzero⟩ Δ r hinc s d₀ hs hd₀ hsound hdist hn hBn v Sv hv hV ε β K₀ α₀ hK₀ hVn hε hβ γ T S ST hT htrace hrate Φ hΦpos hΦtr hΦgibbs R ρbar hρbar hsupp hevol ω hω hmarg A hA hA₁ hint hmaster hsize t ht₀ ht
  · intro n mX mZ HX HZ horth rep ⟨hsyn, hmin, hzero⟩ Δ r hinc s d₀ hs hd₀ hsound hdist hn κ _ v Sv hv hV ε hVn hε R _ _ _ A hA hA₁ ω₀ hω₀ hsupp t ht
    exact PassiveMemory.thm_1_2_c_qubits_ref ⟨HX, HZ, horth⟩ ⟨rep, hsyn, hmin, hzero⟩ Δ r hinc s d₀ hs hd₀ hsound hdist hn v Sv hv hV ε hVn hε R A hA hA₁ ω₀ hω₀ hsupp t ht
  · intro K₀ α₀ κ₀ ε₀ hK₀ hκ₀ hε₀
    exact PassiveMemory.thm_1_1_n0 K₀ α₀ κ₀ ε₀ hK₀ hκ₀ hε₀

end PassiveMemoryTarget
