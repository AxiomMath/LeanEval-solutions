module

public import LeanEval.Ore.Sporadic.ThM.NcXMain
public import LeanEval.Ore.Sporadic.ThM.Inst36
public import LeanEval.Ore.Sporadic.ThM.Inst12a
public import LeanEval.Ore.Sporadic.ThM.Inst12b

/-!
# Th, Ore: bridge from the `Wn_*` words of `NcXW.lean` to the assembled representatives

The non-conjugacy theorems `ncxG_*` (NcXMain.lean) are stated for `thEquivJ.symm (wordProd Wn_c…)`.
The assembled representatives are `r_c12a r_c12b r_c18a r_c18b r_c36a r_c36b` (words `W_c…`) and
`36c := r_c36b⁻¹`.  Here: list equalities `W_c… = Wn_c…`, `wordProd Wn_c36c = (wordProd W_c36b)⁻¹`, and the
`ncB_*` statements for the assembled representatives.
-/

public section

namespace CFSG.LeanEval.Ore.ThM

set_option maxRecDepth 100000

open CFSG.Sporadic.Th CFSG.Sporadic.Th.Max3 CFSG.Sporadic.Th.Native

theorem W_eq_c12a : W_c12a = Wn_c12a := by decide +kernel
theorem W_eq_c12b : W_c12b = Wn_c12b := by decide +kernel
theorem W_eq_c18a : W_c18a = Wn_c18a := by decide +kernel
theorem W_eq_c18b : W_c18b = Wn_c18b := by decide +kernel
theorem W_eq_c36a : W_c36a = Wn_c36a := by decide +kernel
theorem W_eq_c36b : W_c36b = Wn_c36b := by decide +kernel

@[expose] def a36 : List Gen := [Gen.y, Gen.x, Gen.y]
@[expose] def b36 : List Gen := [Gen.y, Gen.y, Gen.y, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x]

theorem W_c36b_eq : W_c36b = a36 ++ b36 ++ invW a36 ++ invW b36 := by decide +kernel
theorem Wn_c36c_eq : Wn_c36c = b36 ++ a36 ++ invW b36 ++ invW a36 := by decide +kernel

theorem wordProd_Wn_c36c : wordProd Wn_c36c = (wordProd W_c36b)⁻¹ := by
  rw [W_c36b_eq, Wn_c36c_eq]
  simp only [wordProd_append, wordProd_invW, mul_inv_rev, inv_inv, mul_assoc]

theorem ncB_c12a_c12b : ¬ IsConj r_c12a r_c12b := by
  have h := ncxG_c12a_c12b
  rw [← W_eq_c12a, ← W_eq_c12b] at h
  exact h

theorem ncB_c18a_c18b : ¬ IsConj r_c18a r_c18b := by
  have h := ncxG_c18a_c18b
  rw [← W_eq_c18a, ← W_eq_c18b] at h
  exact h

theorem ncB_c36a_c36b : ¬ IsConj r_c36a r_c36b := by
  have h := ncxG_c36a_c36b
  rw [← W_eq_c36a, ← W_eq_c36b] at h
  exact h

/-- `36c := (36b)⁻¹` -/
theorem ncB_c36a_c36c : ¬ IsConj r_c36a (r_c36b)⁻¹ := by
  have h := ncxG_c36a_c36c
  rw [wordProd_Wn_c36c, ← W_eq_c36a, map_inv] at h
  exact h

theorem ncB_c36b_c36c : ¬ IsConj r_c36b (r_c36b)⁻¹ := by
  have h := ncxG_c36b_c36c
  rw [wordProd_Wn_c36c, ← W_eq_c36b, map_inv] at h
  exact h

end CFSG.LeanEval.Ore.ThM
