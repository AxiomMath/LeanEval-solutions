module

public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Subgroup.Simple
public import LeanEval.Ore.Lie.PSL.SmallField.Thompson

/-!
# `PSL_n(K)`, small fields

`ore_PSL_smallField`: for `n ≥ 3` and `|K| ≤ n`, every element of `PSL_n(K)` is a commutator.
The argument is in `PSL.SmallField.Thompson`.
-/

public section

namespace CFSG.LeanEval.Ore

/-- Ore's conjecture for `PSL_n(K)` with `n ≥ 3` and `|K| ≤ n`: every element is a commutator. -/
theorem ore_PSL_smallField (n : ℕ) (K : Type) [Field K] [Finite K] (hn : 3 ≤ n) (hK : Nat.card K ≤ n)
    [IsSimpleGroup (Matrix.ProjectiveSpecialLinearGroup (Fin n) K)] (hnc : ¬ IsMulCommutative (Matrix.ProjectiveSpecialLinearGroup (Fin n) K)) :
    commutatorSet (Matrix.ProjectiveSpecialLinearGroup (Fin n) K) = Set.univ := by
  refine Set.eq_univ_of_forall fun p => ?_
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
  by_cases hg : g ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin n) K)
  · refine ⟨1, 1, ?_⟩
    simp only [commutatorElement_one_left]
    exact ((QuotientGroup.eq_one_iff g).2 hg).symm
  · obtain ⟨x, y, z, hz, rfl⟩ := thompson_SL n K hn g hg
    refine ⟨(x : Matrix.ProjectiveSpecialLinearGroup (Fin n) K), y, ?_⟩
    rw [commutatorElement_def]
    have h1 := (QuotientGroup.eq_one_iff z).2 hz
    simp only [QuotientGroup.mk_mul, h1, mul_one, QuotientGroup.mk_inv]

end CFSG.LeanEval.Ore
