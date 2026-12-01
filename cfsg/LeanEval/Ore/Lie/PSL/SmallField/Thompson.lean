module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.GroupTheory.Commutator.Basic
public import LeanEval.Ore.Lie.PSL.SmallField.Criterion
public import LeanEval.Ore.Lie.PSL.SmallField.F3.Main
public import LeanEval.Ore.Lie.PSL.SmallField.Ge4
public import LeanEval.Ore.Lie.PSL.SmallField.F2

public section

namespace CFSG.LeanEval.Ore

open Matrix Polynomial

/-- Thompson's theorem (Trans. AMS 101 (1961); Portugal. Math. 21 (1962); Duke Math. J. 29 (1962)),
in the weak form needed for `PSL`: for `n ≥ 3`, every non-central element of `SL_n(K)` is a
commutator up to a central factor.  Dispatches `|K| ≥ 4` to `thompson_SL_ge4`, `|K| = 2` to `thompson_SL_F2`, `|K| = 3` to `thompson_SL_three`. -/
theorem thompson_SL (n : ℕ) (K : Type) [Field K] [Finite K] (hn : 3 ≤ n)
    (g : Matrix.SpecialLinearGroup (Fin n) K)
    (hg : g ∉ Subgroup.center (Matrix.SpecialLinearGroup (Fin n) K)) :
    ∃ x y z : Matrix.SpecialLinearGroup (Fin n) K,
      z ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin n) K) ∧ g = (x * y * x⁻¹ * y⁻¹) * z := by
  by_cases h4 : 4 ≤ Nat.card K
  · exact thompson_SL_ge4 n K hn h4 g hg
  haveI := Fintype.ofFinite K
  have h2le : 2 ≤ Nat.card K := Finite.one_lt_card
  by_cases h2 : Nat.card K = 2
  · obtain ⟨x, y, h⟩ := thompson_SL_F2 n hn K (by rw [← Nat.card_eq_fintype_card]; exact h2) g
    exact ⟨x, y, 1, Subgroup.one_mem _, by rw [h]; simp⟩
  · have h3 : Nat.card K = 3 := by omega
    exact thompson_SL_three n hn K (by rw [← Nat.card_eq_fintype_card]; exact h3) g hg

end CFSG.LeanEval.Ore
