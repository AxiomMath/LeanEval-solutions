module

public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# split_two: dimension bookkeeping
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem finrank_comap_le (f : V →ₗ[K] V) (p : Submodule K V) :
    finrank K (p.comap f) ≤ finrank K p + finrank K (LinearMap.ker f) := by
  have h := f.lift_rank_comap_le p
  simp only [Cardinal.lift_id] at h
  have e1 := Module.finrank_eq_rank K (p.comap f)
  have e2 := Module.finrank_eq_rank K p
  have e3 := Module.finrank_eq_rank K (LinearMap.ker f)
  rw [← e1, ← e2, ← e3] at h
  exact_mod_cast h

end CFSG.LeanEval.Ore.GLCore
