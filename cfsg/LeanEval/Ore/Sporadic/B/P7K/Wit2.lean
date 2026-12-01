module

public import LeanEval.Ore.Sporadic.B.P7K.RkGen
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BSevenLocalElems
public import LeanEval.Ore.Sporadic.B.P7K.WitAlg
public import LeanEval.Ore.Sporadic.B.P7W2.Wit

/-!
# P7K: D4 commutator witnesses for the class representative `j = 2`

`r_2 = gword [7, 7, 8, 7, 3, 2, 3, 0]` (order 2, 2C; Schreier word from `tools/bm/p7/kinv.md`).
For `a = 1, …, 6` the element `xSeven ^ a * r_2` of `B` is a commutator.
Witnesses: `X = T k` with `T` the inverter of `xSeven` (`tools/bm/p7/inv/t.slp`), `k ∈ K`.
-/

set_option maxRecDepth 100000

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.P7K

open CFSG.Monster.B CFSG.Blueprint CFSG.Monster.GMS CFSG.Monster.Existence
open CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BSeven
open CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BSevenLocal

/-- The word of the class representative `r_2` in the generators `gGen`. -/
@[expose] def wordR2 : List ℕ := [7, 7, 8, 7, 3, 2, 3, 0]

theorem wit2_inv_comm {G : Type*} [Group G] {g x : G} (h : g * x = x * g) :
    g⁻¹ * x = x * g⁻¹ := (Commute.inv_left (show Commute g x from h)).eq

theorem wit2_gl_comm (l : ℕ) : gl l * xSeven = xSeven * gl l := by
  have L := localParts_of_certificate
  have h : ∀ i : Fin 5, gGen i * xSeven = xSeven * gGen i := fun i => by
    fin_cases i
    · exact L.s3_x
    · exact L.s4_x
    · exact L.f_x
    · exact L.u1_x
    · exact L.u2_x
  unfold gl
  split_ifs with hl
  · exact h ⟨l, hl⟩
  · exact wit2_inv_comm (h ⟨(l - 5) % 5, Nat.mod_lt _ (by norm_num)⟩)

theorem wit2_gword_comm (w : List ℕ) : gword w * xSeven = xSeven * gword w := by
  induction w with
  | nil => unfold gword; rw [List.map_nil, List.prod_nil, one_mul, mul_one]
  | cons l w ih =>
    unfold gword at ih ⊢
    rw [List.map_cons, List.prod_cons, mul_assoc, ih, ← mul_assoc, wit2_gl_comm l, mul_assoc]

/-- `xSeven ^ a * r_2` is a commutator of `B` for `0 < a < 7`. -/
theorem wit_j2 (a : ℕ) (ha0 : 0 < a) (ha7 : a < 7) :
    xSeven ^ a * gword wordR2 ∈ commutatorSet NativeSporadic.B := by
  obtain ⟨X, C, hX, hC⟩ := CFSG.LeanEval.Ore.P7W2.wit
  exact pow_mul_mem_commutatorSet xSeven X C (gword wordR2) bSevenElem_parts.x_pow hX
    (wit2_gword_comm _) hC a

end CFSG.LeanEval.Ore.P7K
