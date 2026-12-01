module

public import LeanEval.Ore.Sporadic.B.P7K.RkGen
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BSevenLocalElems
public import LeanEval.Ore.Sporadic.B.P7K.WitAlg
public import LeanEval.Ore.Sporadic.B.P7W9.Wit

/-!
# P7K: D4 commutator witnesses for the class representative `j = 9`

`r_9 = gword [8, 2, 2, 9, 2, 2, 2]` (order 4, square in 2D; Schreier word from `tools/bm/p7/kinv.md`).
For `a = 1, …, 6` the element `xSeven ^ a * r_9` of `B` is a commutator.
Witnesses: `X = T k` with `T` the inverter of `xSeven` (`tools/bm/p7/inv/t.slp`), `k ∈ K`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.P7K

open CFSG.Monster.B CFSG.Blueprint CFSG.Monster.GMS CFSG.Monster.Existence
open CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BSeven
open CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BSevenLocal

/-- The word of the class representative `r_9` in the generators `gGen`. -/
@[expose] def wordR9 : List ℕ := [8, 2, 2, 9, 2, 2, 2]

/-- `xSeven ^ a * r_9` is a commutator of `B` for `0 < a < 7`. -/
theorem wit_j9 (a : ℕ) (ha0 : 0 < a) (ha7 : a < 7) :
    xSeven ^ a * gword wordR9 ∈ commutatorSet NativeSporadic.B := by
  obtain ⟨X, C, hX, hC⟩ := CFSG.LeanEval.Ore.P7W9.wit
  have hx7 : xSeven ^ 7 = 1 := bSevenElem_parts.x_pow
  have hgl : ∀ l, gl l * xSeven = xSeven * gl l := by
    intro l
    have L := localParts_of_certificate
    have key : ∀ i : Fin 5, gGen i * xSeven = xSeven * gGen i := by
      intro i
      fin_cases i
      · exact L.s3_x
      · exact L.s4_x
      · exact L.f_x
      · exact L.u1_x
      · exact L.u2_x
    have key' : ∀ i : Fin 5, (gGen i)⁻¹ * xSeven = xSeven * (gGen i)⁻¹ := fun i =>
      Commute.inv_left (key i)
    unfold gl
    split_ifs
    · exact key _
    · exact key' _
  have hc : ∀ w : List ℕ, gword w * xSeven = xSeven * gword w := by
    intro w
    induction w with
    | nil => simp [gword]
    | cons l w ih =>
      simp only [gword, List.map_cons, List.prod_cons] at ih ⊢
      rw [mul_assoc, ih, ← mul_assoc, hgl, mul_assoc]
  exact pow_mul_mem_commutatorSet xSeven X C _ hx7 hX (hc _) hC a

end CFSG.LeanEval.Ore.P7K
