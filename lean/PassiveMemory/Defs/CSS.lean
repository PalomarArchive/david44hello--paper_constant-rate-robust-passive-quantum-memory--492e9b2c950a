-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Basic.Real.Basic

/-!
# Binary CSS codes

A binary CSS code on `n` qubits is a pair of parity-check matrices `H_X` (`mX` rows) and `H_Z`
(`mZ` rows) over `𝔽₂` with `H_X H_Zᵀ = 0`. A Pauli string `X(x) Z(z)` is described by two vectors
`x z : 𝔽₂ⁿ`; its syndrome is `(H_Z x, H_X z)`, and the energy of that syndrome sector under the
violated-check Hamiltonian is the total number of violated checks `|H_Z x| + |H_X z|`.
-/

@[expose] public section

namespace PassiveMemory

open Matrix

/-- The Hamming weight of a binary vector. -/
def hw {m : ℕ} (x : Fin m → ZMod 2) : ℕ :=
  (Finset.univ.filter fun i => x i ≠ 0).card

/-- The weight of the Pauli string `X(x) Z(z)`: the number of qubits on which it acts nontrivially. -/
def pauliWt {n : ℕ} (x z : Fin n → ZMod 2) : ℕ :=
  (Finset.univ.filter fun i => x i ≠ 0 ∨ z i ≠ 0).card

/-- A binary CSS code: parity-check matrices `H_X`, `H_Z` with `H_X H_Zᵀ = 0`. -/
structure CSSCode (n mX mZ : ℕ) where
  /-- The `X`-type checks (rows). -/
  HX : Matrix (Fin mX) (Fin n) (ZMod 2)
  /-- The `Z`-type checks (rows). -/
  HZ : Matrix (Fin mZ) (Fin n) (ZMod 2)
  /-- `X`-checks and `Z`-checks commute. -/
  orth : HX * HZᵀ = 0

namespace CSSCode

variable {n mX mZ : ℕ}

/-- The number of logical qubits `k = n - rank H_X - rank H_Z`. -/
noncomputable def k (C : CSSCode n mX mZ) : ℕ :=
  n - C.HX.rank - C.HZ.rank

/-- Distance at least `d`: every Pauli string `X(x) Z(z)` commuting with all checks
(`H_Z x = 0`, `H_X z = 0`) that is not in the stabilizer group (`x` in the row space of `H_X` and
`z` in the row space of `H_Z`) has weight at least `d`. -/
def DistAtLeast (C : CSSCode n mX mZ) (d : ℝ) : Prop :=
  ∀ x z : Fin n → ZMod 2, C.HZ *ᵥ x = 0 → C.HX *ᵥ z = 0 →
    ¬ (x ∈ Submodule.span (ZMod 2) (Set.range C.HX) ∧
        z ∈ Submodule.span (ZMod 2) (Set.range C.HZ)) →
    d ≤ (pauliWt x z : ℝ)

/-- Every check has Hamming weight at most `w` (first half of (Q1)). -/
def RowWtLe (C : CSSCode n mX mZ) (w : ℕ) : Prop :=
  (∀ a, hw (C.HX a) ≤ w) ∧ ∀ b, hw (C.HZ b) ≤ w

/-- Every qubit lies in at most `Δ` checks of `H_X` and `H_Z` combined (second half of (Q1)). -/
def IncidenceLe (C : CSSCode n mX mZ) (Δ : ℕ) : Prop :=
  ∀ i : Fin n, (Finset.univ.filter fun a => C.HX a i ≠ 0).card +
    (Finset.univ.filter fun b => C.HZ b i ≠ 0).card ≤ Δ

/-- Neither check matrix has a zero row. -/
def NoZeroRows (C : CSSCode n mX mZ) : Prop :=
  (∀ a, C.HX a ≠ 0) ∧ ∀ b, C.HZ b ≠ 0

/-- (Q3), global linear soundness with constant `s`: every feasible syndrome `j = (H_Z x₀, H_X z₀)`
is produced by some Pauli string of weight at most `|j| / s`, where `|j| = |H_Z x₀| + |H_X z₀|`. -/
def Sound (C : CSSCode n mX mZ) (s : ℝ) : Prop :=
  ∀ x₀ z₀ : Fin n → ZMod 2, ∃ x z : Fin n → ZMod 2,
    C.HZ *ᵥ x = C.HZ *ᵥ x₀ ∧ C.HX *ᵥ z = C.HX *ᵥ z₀ ∧
    (pauliWt x z : ℝ) ≤ ((hw (C.HZ *ᵥ x₀) + hw (C.HX *ᵥ z₀) : ℕ) : ℝ) / s

end CSSCode

/-- The Hamming distance from `u` to the kernel of `M`. -/
noncomputable def distToKer {m n : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod 2)) (u : Fin n → ZMod 2) : ℕ :=
  sInf {r | ∃ y : Fin n → ZMod 2, M *ᵥ y = 0 ∧ hw (u - y) = r}

/-- The normalized soundness inequality `|M u| / m ≥ ρ · dist(u, ker M) / n` for all `u`. -/
def NormSound {m n : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod 2)) (ρ : ℝ) : Prop :=
  ∀ u : Fin n → ZMod 2, ρ * (distToKer M u : ℝ) / n ≤ (hw (M *ᵥ u) : ℝ) / m

end PassiveMemory
