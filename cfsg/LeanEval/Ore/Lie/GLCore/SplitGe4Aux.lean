module

public import LeanEval.Ore.Lie.GLCore.Split

/-!
# `split_ge4`: the three reductions (see `tasks/glcore_splitge4.md`)

Notation: `N = 2 + n`, `D = A - 1`, `B = A⁻¹`, `L = span (ℓ₁, ℓ₂)` (row vectors), `U = ker ℓ₁ ∩ ker ℓ₂`.
* Phase A (`exists_goodL`): choose `ℓ₁ ℓ₂` (the functionals; `U` is the future complement).
* Phase B (`exists_goodW`): choose `x₁ x₂` (the future `W`) inside `P = D⁻¹ U`.
* Phase C (`splitData_of_goodLW`): biorthogonal data, Schur complement good.
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Matrix Polynomial

variable {K : Type*} [Field K] {N : ℕ}

/-- Good set over larger fields. -/
@[expose] def GoodG {n : ℕ} (A : Matrix (Fin n) (Fin n) K) : Prop :=
  A = 1 ∨ ∀ c : K, 2 ≤ (A - c • 1).rank

/-- Conditions on the pair of functionals. -/
@[expose] def GoodL (A : Matrix (Fin N) (Fin N) K) (c0 r0 l1 l2 : Fin N → K) : Prop :=
  -- R0: independent
  LinearIndependent K ![l1, l2] ∧
  -- R1: `T L ∩ L = 0`, where `T l = l ᵥ* (A - 1)`
  (∀ a b : K, a • (l1 ᵥ* (A - 1)) + b • (l2 ᵥ* (A - 1)) ∈ Submodule.span K {l1, l2} →
      a • (l1 ᵥ* (A - 1)) + b • (l2 ᵥ* (A - 1)) = 0) ∧
  -- R2: `T L ≠ 0`
  (l1 ᵥ* (A - 1) ≠ 0 ∨ l2 ᵥ* (A - 1) ≠ 0) ∧
  -- R3: `c0 ∉ U`
  (l1 ⬝ᵥ c0 ≠ 0 ∨ l2 ⬝ᵥ c0 ≠ 0) ∧
  -- R4: `r0 ∉ T L`
  r0 ∉ Submodule.span K {l1 ᵥ* (A - 1), l2 ᵥ* (A - 1)} ∧
  -- R5: `U ∩ range (A - 1) ≠ 0`
  (∃ v w : Fin N → K, v ≠ 0 ∧ (A - 1) *ᵥ w = v ∧ l1 ⬝ᵥ v = 0 ∧ l2 ⬝ᵥ v = 0) ∧
  -- R6: `B_s = A⁻¹ - s` has rank `≥ 2` on `U`, for every `s`
  (∀ s : K, ∃ u1 u2 : Fin N → K, l1 ⬝ᵥ u1 = 0 ∧ l2 ⬝ᵥ u1 = 0 ∧ l1 ⬝ᵥ u2 = 0 ∧ l2 ⬝ᵥ u2 = 0 ∧
      LinearIndependent K ![(A⁻¹ - s • 1) *ᵥ u1, (A⁻¹ - s • 1) *ᵥ u2])

/-- Conditions on the pair `x₁ x₂` spanning `W`, relative to `GoodL`. -/
@[expose] def GoodW (A : Matrix (Fin N) (Fin N) K) (r0 l1 l2 x1 x2 : Fin N → K) : Prop :=
  -- `ℓ_i x_j` invertible: `W ∩ U = 0`
  (l1 ⬝ᵥ x1) * (l2 ⬝ᵥ x2) - (l1 ⬝ᵥ x2) * (l2 ⬝ᵥ x1) ≠ 0 ∧
  -- `D W ⊆ U`
  (l1 ⬝ᵥ ((A - 1) *ᵥ x1) = 0 ∧ l2 ⬝ᵥ ((A - 1) *ᵥ x1) = 0 ∧
    l1 ⬝ᵥ ((A - 1) *ᵥ x2) = 0 ∧ l2 ⬝ᵥ ((A - 1) *ᵥ x2) = 0) ∧
  -- `D W ≠ 0`
  ((A - 1) *ᵥ x1 ≠ 0 ∨ (A - 1) *ᵥ x2 ≠ 0) ∧
  -- `r0|_W ≠ 0`
  (r0 ⬝ᵥ x1 ≠ 0 ∨ r0 ⬝ᵥ x2 ≠ 0) ∧
  -- the rank condition survives the quotient by `W`
  (∀ s : K, ∃ u1 u2 : Fin N → K, l1 ⬝ᵥ u1 = 0 ∧ l2 ⬝ᵥ u1 = 0 ∧ l1 ⬝ᵥ u2 = 0 ∧ l2 ⬝ᵥ u2 = 0 ∧
      ∀ a b e1 e2 : K, a • ((A⁻¹ - s • 1) *ᵥ u1) + b • ((A⁻¹ - s • 1) *ᵥ u2) = e1 • x1 + e2 • x2 →
        a = 0 ∧ b = 0)

end CFSG.LeanEval.Ore.GLCore
