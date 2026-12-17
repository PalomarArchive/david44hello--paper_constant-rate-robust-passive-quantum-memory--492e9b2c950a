-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Defs.Operators
public import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
# Heisenberg evolution

The Heisenberg-evolved operator `S(t) = e^{itH} S e^{-itH}`.
-/

@[expose] public section

namespace PassiveMemory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]

/-- The Heisenberg evolution `S(t) = e^{itH} S e^{-itH}`. -/
noncomputable def heis (H S : E →L[ℂ] E) (t : ℝ) : E →L[ℂ] E :=
  NormedSpace.exp ((t * Complex.I) • H) * S * NormedSpace.exp ((-(t * Complex.I)) • H)

end PassiveMemory
