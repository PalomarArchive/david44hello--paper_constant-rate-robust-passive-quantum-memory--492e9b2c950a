-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Defs.Decoder
public import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-!
# The decoder with a reference system

A reference system is a finite-dimensional complex inner product space `R`. Physical operators act on
`Qubits n ⊗ R` as `X ⊗ I_R` (`X.rTensor R`). For an operator `A` on `(code space) ⊗ R`, the decoded
observable is `D = Σ_j (E_j ⊗ I) A (E_j ⊗ I)†`, the Heisenberg-picture decoder `(𝒟† ⊗ id_R)(A)`.
-/

@[expose] public section

namespace PassiveMemory

open scoped TensorProduct

/-- `Qubits n ⊗ R` is finite-dimensional, hence complete. -/
instance instCompleteSpaceQubitsTensor (n : ℕ) (R : Type*) [NormedAddCommGroup R] [InnerProductSpace ℂ R]
    [FiniteDimensional ℂ R] : CompleteSpace (Qubits n ⊗[ℂ] R) :=
  FiniteDimensional.complete ℂ _

namespace CSSCode

variable {n mX mZ : ℕ}

/-- The decoded observable `D = Σ_j (E_j ⊗ I) A (E_j ⊗ I)†` of an operator `A` on
`Qubits n ⊗ R`, summed over the feasible syndromes with their fixed representatives `E_j`. -/
noncomputable def decObsRef (C : CSSCode n mX mZ) (E : MinWeightReps C) (R : Type*)
    [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
    (A : (Qubits n ⊗[ℂ] R) →L[ℂ] (Qubits n ⊗[ℂ] R)) : (Qubits n ⊗[ℂ] R) →L[ℂ] (Qubits n ⊗[ℂ] R) :=
  ∑ j ∈ C.feasible, (pauli (E.rep j).1 (E.rep j).2).rTensor R * A *
    star ((pauli (E.rep j).1 (E.rep j).2).rTensor R)

end CSSCode

end PassiveMemory
