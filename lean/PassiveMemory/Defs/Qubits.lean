-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Defs.Operators
public import PassiveMemory.Defs.CSS
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Qubits, Pauli strings and the CSS check Hamiltonian

The space of `n` qubits is `ℂ^{𝔽₂ⁿ}` with orthonormal basis `|y⟩` indexed by bit strings `y`.
The Pauli string `X(x) Z(z)` maps `|y⟩` to `(-1)^{z·y} |y + x⟩`. An operator is supported on a set
`S` of qubits when it commutes with the single-qubit Paulis `X_i` and `Z_i` at every qubit `i ∉ S`
(equivalently, it acts as `T_S ⊗ I` on the remaining qubits).
-/

@[expose] public section

namespace PassiveMemory

open Matrix

/-- The space of `n` qubits. -/
abbrev Qubits (n : ℕ) : Type := EuclideanSpace ℂ (Fin n → ZMod 2)

/-- The sign `(-1)^{z·y}`. -/
def pauliSign {n : ℕ} (z y : Fin n → ZMod 2) : ℂ :=
  if z ⬝ᵥ y = 0 then 1 else -1

/-- The matrix of the Pauli string `X(x) Z(z)`: column `y` has the single entry `(-1)^{z·y}` in row
`y + x`. -/
def pauliMatrix {n : ℕ} (x z : Fin n → ZMod 2) : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ :=
  fun y' y => if y' = y + x then pauliSign z y else 0

/-- The Pauli string `X(x) Z(z)` as an operator: `X(x) Z(z) |y⟩ = (-1)^{z·y} |y + x⟩`. -/
noncomputable def pauli {n : ℕ} (x z : Fin n → ZMod 2) : Qubits n →L[ℂ] Qubits n :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n → ZMod 2) (pauliMatrix x z)

/-- The single-qubit Pauli `X_i`. -/
noncomputable def pauliX {n : ℕ} (i : Fin n) : Qubits n →L[ℂ] Qubits n :=
  pauli (Pi.single i 1) 0

/-- The single-qubit Pauli `Z_i`. -/
noncomputable def pauliZ {n : ℕ} (i : Fin n) : Qubits n →L[ℂ] Qubits n :=
  pauli 0 (Pi.single i 1)

/-- `T` is supported on the set `S` of qubits: it commutes with `X_i` and `Z_i` for every `i ∉ S`. -/
def SupportedOn {n : ℕ} (T : Qubits n →L[ℂ] Qubits n) (S : Finset (Fin n)) : Prop :=
  ∀ i, i ∉ S → Commute T (pauliX i) ∧ Commute T (pauliZ i)

/-- The unnormalized violated-check Hamiltonian `H₀ = Σ_a (I - C_a)/2` of a CSS code, summed over
the `X`-checks `X(H_X a)` and the `Z`-checks `Z(H_Z b)`. -/
noncomputable def checkHam {n mX mZ : ℕ} (C : CSSCode n mX mZ) : Qubits n →L[ℂ] Qubits n :=
  (∑ a, (1 / 2 : ℂ) • (1 - pauli (C.HX a) 0)) + ∑ b, (1 / 2 : ℂ) • (1 - pauli 0 (C.HZ b))

end PassiveMemory
