module

public import LeanEval.Ore.Sporadic.BD.P3A.SideDefs
public import LeanEval.Ore.Sporadic.BD.P3A.S0Facts
public import LeanEval.Ore.Sporadic.BD.P3A.TauFacts
public import LeanEval.Ore.Sporadic.BD.P3A.BSide

/-!
# P3A: the involution `τ`

`τ = regS 34` (found by `tools/bm`; facts in `TauFacts.lean`).
-/

public section

namespace CFSG.HardMathSupport.Dickson.I271

open CFSG.Monster.GMS CFSG.Monster.B CFSG.Monster.B.TwoA CFSG.Monster.B.TwoA.Amalgam CFSG.Monster.B.Fischer
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance CFSG.Sporadic.Bridge CFSG.Sporadic.Bridge.TwoGen
  CFSG.LeanEval.Ore.P3A CFSG.LeanEval.Ore.Fi22S CFSG.Blueprint CFSG.Monster.Existence
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BSeven

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

attribute [local instance] commutatorElement

set_option maxRecDepth 100000 in
/-- A 2A involution inverting `s0 = regS 37` and centralising `C = regS 110`, `D = regS 161`
(in `N(⟨s0⟩) = S3 × Fi22:2`, the `S3` factor): it is the program register `regS 34`. -/
theorem side_tau : ∃ τ, TauFacts (regS 37) (regS 110) (regS 161) τ := by
  obtain ⟨h2, hinv, hC, hD⟩ := tau_facts
  obtain ⟨h3, -⟩ := s0_facts
  have hne : regS 34 ≠ 1 := by
    intro h
    have := regS_34_rank
    rw [h] at this
    simp at this
  have hord : orderOf (regS 34) = 2 := orderOf_eq_prime (by rw [sq]; exact h2) hne
  have hτ0 : BabyInv 0 (regS 34) := babyInv_zero_of_rank_1860 hord regS_34_rank
  refine ⟨regS 34, h2, babyTableIII.2 0 _ _ hτ0 babyInv_zero_alphaB, ?_, hC, hD⟩
  have hinv' : (regS 34)⁻¹ = regS 34 := inv_eq_of_mul_eq_one_right h2
  have hs : (regS 37)⁻¹ = regS 37 ^ 2 := by
    rw [inv_eq_iff_mul_eq_one, ← pow_succ']; exact h3
  rw [hinv', hs, hinv, mul_assoc, h2, mul_one]

end CFSG.HardMathSupport.Dickson.I271
