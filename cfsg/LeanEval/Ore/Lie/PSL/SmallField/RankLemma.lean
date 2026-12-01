module

public import LeanEval.Ore.Lie.PSL.SmallField.RegGood
public import Mathlib.LinearAlgebra.Matrix.Rank

public section

namespace CFSG.LeanEval.Ore.F2

open Matrix Module

universe u

variable {K : Type u} [Field K]

theorem rank_ge_two {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (hn : 3 < n) (hA : Good A) :
    2 ≤ Matrix.rank (A - 1) := by
  by_contra hlt
  push Not at hlt
  have hM1 : A - 1 ≠ 0 := fun h => hA.2.2 hn (sub_eq_zero.1 h)
  have hpos : 0 < Matrix.rank (A - 1) := by
    rcases Nat.eq_zero_or_pos (Matrix.rank (A - 1)) with h | h
    · exfalso
      apply hM1
      have h0 : LinearMap.range (A - 1).mulVecLin = ⊥ := by
        apply Submodule.finrank_eq_zero.1
        exact h
      ext i j
      have : (A - 1).mulVecLin (Pi.single j 1) = 0 := by
        have hm : (A - 1).mulVecLin (Pi.single j 1) ∈ LinearMap.range (A - 1).mulVecLin :=
          ⟨_, rfl⟩
        rw [h0] at hm
        simpa using hm
      have := congrFun this i
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one] at this
      simpa using this
    · exact h
  have hr1 : Matrix.rank (A - 1) = 1 := by omega
  apply hA.2.1
  have h1 : finrank K (LinearMap.range (A - 1).mulVecLin) = 1 := hr1
  obtain ⟨v, hv0, hv⟩ := finrank_eq_one_iff'.1 h1
  obtain ⟨j, hj⟩ : ∃ j, v.1 j ≠ 0 := by
    by_contra h; push Not at h
    apply hv0
    ext i; exact h i
  have hcol : ∀ i' i, (A - 1) i i' = ((A - 1) j i' / v.1 j) * v.1 i := by
    intro i' i
    have hm : (A - 1).mulVecLin (Pi.single i' 1) ∈ LinearMap.range (A - 1).mulVecLin := ⟨_, rfl⟩
    obtain ⟨c, hc⟩ := hv ⟨_, hm⟩
    have hc' : ∀ t, c * v.1 t = (A - 1) t i' := by
      intro t
      have h2 : (c • v.1) t = ((A - 1).mulVecLin (Pi.single i' 1)) t :=
        congrFun (congrArg Subtype.val hc) t
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one] at h2
      simpa [mul_comm] using h2
    have hcj : c = (A - 1) j i' / v.1 j := by
      rw [eq_div_iff hj, hc' j]
    rw [← hcj, hc' i]
  refine ⟨v.1, fun i => (A - 1) j i / v.1 j, ?_, ?_, ?_⟩
  · intro h; apply hv0; exact Subtype.ext h
  · intro h
    apply hM1
    ext i i'
    rw [hcol i' i]
    have := congrFun h i'
    simp only [Pi.zero_apply] at this
    rw [this, zero_mul]; rfl
  · ext i i'
    rw [hcol i' i, vecMulVec_apply]; ring

end CFSG.LeanEval.Ore.F2
