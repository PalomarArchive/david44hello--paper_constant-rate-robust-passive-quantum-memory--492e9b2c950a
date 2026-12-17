-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Defs.Qubits

/-!
# The minimum-weight syndrome decoder

A syndrome is a pair `j = (j_Z, j_X)`; the Pauli string `X(x) Z(z)` has syndrome `(H_Z x, H_X z)`,
and the syndrome sector of `j` has check energy `|j| = |j_Z| + |j_X|`. For every feasible syndrome a
representative Pauli string of minimum weight is fixed once and for all, with the identity for the
zero syndrome. For an operator `A` on the code space, the decoded observable is
`D = Σ_j E_j A E_j†`, the sum over the feasible syndromes `j` with representatives `E_j`; in the
coordinates `ℋ_phys ≅ ℋ_syn ⊗ ℋ_log` this is `I_syn ⊗ A`, the Heisenberg-picture decoder applied to `A`.
-/

@[expose] public section

namespace PassiveMemory

open Matrix

/-- Syndromes `(j_Z, j_X)`. -/
abbrev Syndrome (mX mZ : ℕ) : Type := (Fin mZ → ZMod 2) × (Fin mX → ZMod 2)

namespace CSSCode

variable {n mX mZ : ℕ}

/-- The syndrome `(H_Z x, H_X z)` of the Pauli string `X(x) Z(z)`. -/
def syndrome (C : CSSCode n mX mZ) (x z : Fin n → ZMod 2) : Syndrome mX mZ :=
  (C.HZ *ᵥ x, C.HX *ᵥ z)

/-- The feasible syndromes: those of some Pauli string. -/
noncomputable def feasible (C : CSSCode n mX mZ) : Finset (Syndrome mX mZ) :=
  Finset.univ.image fun p : (Fin n → ZMod 2) × (Fin n → ZMod 2) => C.syndrome p.1 p.2

/-- The code space projection `1{H₀ ≤ 0}`, onto the common `+1` eigenspace of all checks. -/
noncomputable def codeProj (C : CSSCode n mX mZ) : Qubits n →L[ℂ] Qubits n :=
  specProj (checkHam C) 0

/-- A fixed choice of minimum-weight representatives: for every feasible syndrome `j`, a Pauli
string `rep j` with syndrome `j` and minimum weight among all Pauli strings with syndrome `j`;
the zero syndrome has the identity. -/
structure MinWeightReps (C : CSSCode n mX mZ) where
  /-- The representative `(x, z)` of `X(x) Z(z)`. -/
  rep : Syndrome mX mZ → (Fin n → ZMod 2) × (Fin n → ZMod 2)
  rep_syndrome : ∀ j ∈ C.feasible, C.syndrome (rep j).1 (rep j).2 = j
  rep_min : ∀ j ∈ C.feasible, ∀ x z : Fin n → ZMod 2, C.syndrome x z = j →
    pauliWt (rep j).1 (rep j).2 ≤ pauliWt x z
  rep_zero : rep 0 = 0

/-- The decoded observable `D = Σ_j E_j A E_j†` of an operator `A` on the code space, summed over
the feasible syndromes with their fixed representatives `E_j`. -/
noncomputable def decObs (C : CSSCode n mX mZ) (E : MinWeightReps C) (A : Qubits n →L[ℂ] Qubits n) :
    Qubits n →L[ℂ] Qubits n :=
  ∑ j ∈ C.feasible, pauli (E.rep j).1 (E.rep j).2 * A * star (pauli (E.rep j).1 (E.rep j).2)

end CSSCode

end PassiveMemory
