module

public import LeanEval.Ore.Lie.PSL.SmallField.F3.SplitFourHiL4
public import LeanEval.Ore.Lie.PSL.SmallField.F3.SplitFourHiMain

/-!
`n = 4`, `rank (A - 1) = 4`, `rank (A + 1) = 2`.
-/

public section

namespace CFSG.LeanEval.Ore.F3

open Matrix Module CFSG.LeanEval.Ore.F2

universe u

variable {K : Type u} [Field K] [Fintype K]

theorem four_hi_rho4 (hK : Fintype.card K = 3)
    (A : Matrix (Fin (2 + 2)) (Fin (2 + 2)) K) (hA : GoodZ A)
    (c0 r0 : Fin (2 + 2) → K) (hc : c0 ≠ 0) (hr : r0 ≠ 0) (hρ : (A - 1).rank = 4)
    (hN2 : (A + 1).rank = 2) :
    ∃ (T Ti : Matrix (Fin (2 + 2)) (Fin (2 + 2)) K) (r c : Fin (2 + 1) → K)
      (D' : Matrix (Fin (2 + 1)) (Fin (2 + 1)) K),
      T * Ti = 1 ∧ Ti * T = 1 ∧ T * A * Ti = rblk 1 r c (D' + vecMulVec c r) ∧
      (T *ᵥ c0) 0 = 1 ∧ (r0 ᵥ* Ti) 0 = 1 ∧ c ≠ 0 ∧ r ≠ 0 ∧ GoodZ D' := by
  have hAu : IsUnit A.det := by rw [hA.1]; exact isUnit_one
  have hNe := add_one_eq_sub_one_sub_one hK A
  have hA' : ((A - 1) + 1).rank = 4 := by rw [sub_add_cancel]; exact rank_A_eq A hAu
  obtain ⟨l, hlc, h1, hc', h6, hcos⟩ :=
    exists_l4 hK (A - 1) (A + 1) r0 c0 hc hρ hA' hNe hN2
  have hind := indep3 (A - 1) r0 l hr h1 hc'
  obtain ⟨u, hru, hlu, hlMu, hMu, huP⟩ := exists_u4 hK (A - 1) (A + 1) r0 l hind hρ hN2 hcos
  have hlM : l ᵥ* (A - 1) ≠ 0 := by
    intro h
    have := hind 0 0 1 (by simp [h])
    exact one_ne_zero this.2.2
  refine split_exists3_of_pair 2 A hA c0 r0 u l hlu hru hlc hMu
    (by rw [Matrix.dotProduct_mulVec]; exact hlMu) hlM (Or.inl (by omega)) ?_
  right; right
  refine ⟨hN2, exists_ker_of_not_range _ _ h6, ?_⟩
  intro y hy
  apply huP
  refine ⟨u - y, ?_⟩
  show (A + 1) *ᵥ (u - y) = u
  rw [Matrix.mulVec_sub, hy, add_mulVec, one_mulVec]
  abel

end CFSG.LeanEval.Ore.F3
