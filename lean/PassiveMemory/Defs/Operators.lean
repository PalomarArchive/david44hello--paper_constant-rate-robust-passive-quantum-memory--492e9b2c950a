-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Operators on a finite-dimensional Hilbert space

Physical operators are continuous linear maps `E →L[ℂ] E` on a finite-dimensional complex inner product
space `E`, with the operator norm. Products are compositions. Spectral projections and Gibbs weights are
given by the continuous functional calculus of a self-adjoint operator.
-/

@[expose] public section

namespace PassiveMemory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]

/-- The spectral projection `1{A ≤ t}` of a self-adjoint operator `A`. The paper writes
`P_a = 1{H₀ ≤ a n}` and `Q_a = 1{H ≤ a n}`; these are `specProj H₀ (a * n)` and `specProj H (a * n)`. -/
noncomputable def specProj (A : E →L[ℂ] E) (t : ℝ) : E →L[ℂ] E :=
  cfc (fun x : ℝ => if x ≤ t then (1 : ℝ) else 0) A

/-- The trace of an operator. -/
noncomputable def tr (A : E →L[ℂ] E) : ℂ :=
  LinearMap.trace ℂ E (A : E →ₗ[ℂ] E)

/-- The Gibbs weight `exp(-β H)` of a self-adjoint operator `H`. -/
noncomputable def gibbsWeight (β : ℝ) (H : E →L[ℂ] E) : E →L[ℂ] E :=
  cfc (fun x : ℝ => Real.exp (-β * x)) H

/-- The Gibbs state `σ_β = exp(-β H) / Tr exp(-β H)`. -/
noncomputable def gibbsState (β : ℝ) (H : E →L[ℂ] E) : E →L[ℂ] E :=
  (tr (gibbsWeight β H))⁻¹ • gibbsWeight β H

/-- A density operator: positive with trace one. -/
def IsDensity (ρ : E →L[ℂ] E) : Prop :=
  ρ.IsPositive ∧ tr ρ = 1

/-- The bandwidth condition: `A` maps the spectral subspace `{H₀ ≤ t}` into `{H₀ ≤ t + B}`
for every real `t`, i.e. `A` has no matrix elements between `H₀`-eigenspaces whose energies differ
by more than `B` upward. (For self-adjoint `A` this is the two-sided condition.) -/
def HasBandwidth (H₀ A : E →L[ℂ] E) (B : ℝ) : Prop :=
  ∀ t : ℝ, (1 - specProj H₀ (t + B)) * A * specProj H₀ t = 0

/-- The window exponent `η = λ log 2 / (2B)`. -/
noncomputable def eta (lam B : ℝ) : ℝ :=
  lam * Real.log 2 / (2 * B)

/-- The confinement exponent `κ₀ = min {η, log 2}`. -/
noncomputable def kappa0 (lam B : ℝ) : ℝ :=
  min (eta lam B) (Real.log 2)

end PassiveMemory
