module

public import LeanEval.Ore.Lie.PSL.SmallField.Ge4.Defs
public import Mathlib.LinearAlgebra.Matrix.Notation

public section

namespace CFSG.LeanEval.Ore

open Matrix

/-- The Sourour data `(x, φ, w₁, w₂, w₃)` for a matrix `A` (see `step_of_xphi`). -/
@[expose] def XPhiData {K : Type*} [Field K] {N : ℕ} (A : Matrix (Fin N) (Fin N) K)
    (ρ κ : Fin N → K) : Prop :=
  ∃ (x : Fin N → K) (φ : (Fin N → K) →ₗ[K] K) (w1 w2 w3 : Fin N → K),
      φ x = 1 ∧ φ (A *ᵥ x) = 1 ∧ LinearIndependent K ![x, A *ᵥ x] ∧
      (∃ w, φ w = 0 ∧ φ (A *ᵥ w) ≠ 0) ∧ ρ ⬝ᵥ x ≠ 0 ∧ φ κ ≠ 0 ∧
      φ w1 = 0 ∧ φ w2 = 0 ∧ φ w3 = 0 ∧
      LinearIndependent K ![A *ᵥ w1 - w1, A *ᵥ w2 - w2, A *ᵥ x] ∧
      LinearIndependent K ![w3, A *ᵥ w3 - φ (A *ᵥ w3) • (A *ᵥ x)]

end CFSG.LeanEval.Ore
