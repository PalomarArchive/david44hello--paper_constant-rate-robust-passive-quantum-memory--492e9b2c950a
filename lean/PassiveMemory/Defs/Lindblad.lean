-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Defs.Operators
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Local Lindblad generators

A generator of the form `L(ρ) = -i γ [H, ρ] + Σ_μ T_μ ρ S_μ†`, with a coherent rate `γ` and finitely
many pairs of operators `(T_μ, S_μ)`.
-/

@[expose] public section

namespace PassiveMemory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]

/-- The generator `L(ρ) = -i γ [H, ρ] + Σ_μ T_μ ρ S_μ†` (Schrödinger picture). -/
noncomputable def lindbladLocal {ι : Type*} [Fintype ι] (γ : ℝ) (H : E →L[ℂ] E)
    (T S : ι → E →L[ℂ] E) (ρ : E →L[ℂ] E) : E →L[ℂ] E :=
  (-(Complex.I * γ)) • (H * ρ - ρ * H) + ∑ μ, T μ * ρ * star (S μ)

end PassiveMemory
