module

public import LeanEval.Ore.Sporadic.Fi24D.NonConjPow
public import LeanEval.Ore.Sporadic.Fi24D.NonConj39
import CFSG.Certificates.Kernel.Common.Harness

/-!
# Fi24-D: Fix = 0 pairs separated by powers

`g ~ h ⟹ g^k ~ h^k`: `21b ≁ 21c, 21d` (cubes in `7a`, `7b`, `7b`: Fix 21, 0, 0) and
`24c, 24d ≁ 24f, 24g` (squares in `12i, 12j` vs `12k`: Fix 0 vs 2).
-/

public section

namespace CFSG.LeanEval.Ore.Fi24D

open CFSG.Sporadic.Fi24 CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt CFSG.KC.Fi24FixP

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

set_option Elab.async false

/-- If the `k`-th powers of two elements are not conjugate, neither are the elements. -/
theorem not_isConj_of_pow {G : Type*} [Group G] {g h : G} (k : ℕ)
    (hn : ¬ IsConj (g ^ k) (h ^ k)) : ¬ IsConj g h := by
  intro hc
  obtain ⟨c, hc⟩ := isConj_iff.1 hc
  exact hn (isConj_iff.2 ⟨c, by rw [← hc, conj_pow]⟩)

/-- If the Boolean fixed-point check `fixOK` succeeds for the `k`-fold repeated word of class `i`, then the `k`-th power of `rep i` fixes exactly `c` points. -/
theorem fix_pow (i : Fin 108) (k : ℕ) {c : ℕ}
    (h : fixOK (planeL CFSG.KD.Fi24Net.NW) (List.replicate k (word i)).flatten c = true) :
    Nat.card {x : Fin 306936 // rep i ^ k • x = x} = c := by
  rw [rep, ← wordElt_replicate]
  refine CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound ?_ h
  intro l hl
  obtain ⟨u, hu, hlu⟩ := List.mem_flatten.1 hl
  rw [List.eq_of_mem_replicate hu] at hlu
  exact word_lt i l hlu

/-- Boolean fixed-point check: the 3-th power of the representative of class 69 fixes exactly 21 points. -/
theorem fixp_69 : fixOK (planeL CFSG.KD.Fi24Net.NW) (List.replicate 3 (word 69)).flatten 21 = true := by quickRfl
/-- Boolean fixed-point check: the 3-th power of the representative of class 70 fixes exactly 0 points. -/
theorem fixp_70 : fixOK (planeL CFSG.KD.Fi24Net.NW) (List.replicate 3 (word 70)).flatten 0 = true := by quickRfl
/-- Boolean fixed-point check: the 3-th power of the representative of class 71 fixes exactly 0 points. -/
theorem fixp_71 : fixOK (planeL CFSG.KD.Fi24Net.NW) (List.replicate 3 (word 71)).flatten 0 = true := by quickRfl
/-- Boolean fixed-point check: the 2-th power of the representative of class 77 fixes exactly 0 points. -/
theorem fixp_77 : fixOK (planeL CFSG.KD.Fi24Net.NW) (List.replicate 2 (word 77)).flatten 0 = true := by quickRfl
/-- Boolean fixed-point check: the 2-th power of the representative of class 78 fixes exactly 0 points. -/
theorem fixp_78 : fixOK (planeL CFSG.KD.Fi24Net.NW) (List.replicate 2 (word 78)).flatten 0 = true := by quickRfl
/-- Boolean fixed-point check: the 2-th power of the representative of class 80 fixes exactly 2 points. -/
theorem fixp_80 : fixOK (planeL CFSG.KD.Fi24Net.NW) (List.replicate 2 (word 80)).flatten 2 = true := by quickRfl
/-- Boolean fixed-point check: the 2-th power of the representative of class 81 fixes exactly 2 points. -/
theorem fixp_81 : fixOK (planeL CFSG.KD.Fi24Net.NW) (List.replicate 2 (word 81)).flatten 2 = true := by quickRfl

/-- The class representatives `rep 69` and `rep 70` are not conjugate in `J`. -/
theorem nonconj_69_70 : ¬ IsConj (rep 69) (rep 70) :=
  not_isConj_of_pow 3 (nonconj_of_fix_ne_aux (by
    rw [fix_pow 69 3 fixp_69, fix_pow 70 3 fixp_70]; decide))

/-- The class representatives `rep 69` and `rep 71` are not conjugate in `J`. -/
theorem nonconj_69_71 : ¬ IsConj (rep 69) (rep 71) :=
  not_isConj_of_pow 3 (nonconj_of_fix_ne_aux (by
    rw [fix_pow 69 3 fixp_69, fix_pow 71 3 fixp_71]; decide))

/-- The class representatives `rep 77` and `rep 80` are not conjugate in `J`. -/
theorem nonconj_77_80 : ¬ IsConj (rep 77) (rep 80) :=
  not_isConj_of_pow 2 (nonconj_of_fix_ne_aux (by
    rw [fix_pow 77 2 fixp_77, fix_pow 80 2 fixp_80]; decide))

/-- The class representatives `rep 77` and `rep 81` are not conjugate in `J`. -/
theorem nonconj_77_81 : ¬ IsConj (rep 77) (rep 81) :=
  not_isConj_of_pow 2 (nonconj_of_fix_ne_aux (by
    rw [fix_pow 77 2 fixp_77, fix_pow 81 2 fixp_81]; decide))

/-- The class representatives `rep 78` and `rep 80` are not conjugate in `J`. -/
theorem nonconj_78_80 : ¬ IsConj (rep 78) (rep 80) :=
  not_isConj_of_pow 2 (nonconj_of_fix_ne_aux (by
    rw [fix_pow 78 2 fixp_78, fix_pow 80 2 fixp_80]; decide))

/-- The class representatives `rep 78` and `rep 81` are not conjugate in `J`. -/
theorem nonconj_78_81 : ¬ IsConj (rep 78) (rep 81) :=
  not_isConj_of_pow 2 (nonconj_of_fix_ne_aux (by
    rw [fix_pow 78 2 fixp_78, fix_pow 81 2 fixp_81]; decide))

end CFSG.LeanEval.Ore.Fi24D
