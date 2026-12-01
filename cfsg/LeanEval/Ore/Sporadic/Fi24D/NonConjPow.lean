module

public import Certificates.Kernel.Sporadic.Fi24Base.Check
public import Certificates.Kernel.Sporadic.Fi24Net.Letters
public import LeanEval.Ore.Sporadic.Fi24D.NonConj
public import LeanEval.Ore.Sporadic.Fi24D.EvalGrp
import CFSG.Certificates.Kernel.Common.Harness

/-!
# Fi24-D: non-conjugacy by squares

`g ~ h ⟹ g² ~ h²`, so the fixed-point counts of the squares (kernel-evaluated on the doubled
words) separate: `6h ≁ 6i`, `6i ≁ 6j` (squares in `3d`, `3c`, `3d`: Fix 162, 378, 162) and
`24a ≁ 24b` (squares in `12a`, `12c`: Fix 36, 12).
-/

public section

namespace CFSG.LeanEval.Ore.Fi24D

open CFSG.Sporadic.Fi24 CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt CFSG.KC.Fi24FixP

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

set_option Elab.async false

/-- If the squares of two elements are not conjugate, neither are the elements. -/
theorem not_isConj_of_sq {G : Type*} [Group G] {g h : G} (hn : ¬ IsConj (g ^ 2) (h ^ 2)) :
    ¬ IsConj g h := by
  intro hc
  obtain ⟨c, hc⟩ := isConj_iff.1 hc
  exact hn (isConj_iff.2 ⟨c, by rw [← hc, conj_pow]⟩)

/-- If the Boolean fixed-point check `fixOK` succeeds for the doubled word of class `i`, then the square of `rep i` fixes exactly `c` points. -/
theorem fix_sq (i : Fin 108) {c : ℕ}
    (h : fixOK (planeL CFSG.KD.Fi24Net.NW) (word i ++ word i) c = true) :
    Nat.card {x : Fin 306936 // rep i ^ 2 • x = x} = c := by
  rw [pow_two, rep, ← wordElt_append]
  refine CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound ?_ h
  intro l hl
  rcases List.mem_append.1 hl with hl | hl <;> exact word_lt i l hl

/-- Boolean fixed-point check: the square of the representative of class 19 fixes exactly 162 points. -/
theorem fixsq_19 : fixOK (planeL CFSG.KD.Fi24Net.NW) (word 19 ++ word 19) 162 = true := by quickRfl
/-- Boolean fixed-point check: the square of the representative of class 20 fixes exactly 378 points. -/
theorem fixsq_20 : fixOK (planeL CFSG.KD.Fi24Net.NW) (word 20 ++ word 20) 378 = true := by quickRfl
/-- Boolean fixed-point check: the square of the representative of class 21 fixes exactly 162 points. -/
theorem fixsq_21 : fixOK (planeL CFSG.KD.Fi24Net.NW) (word 21 ++ word 21) 162 = true := by quickRfl
/-- Boolean fixed-point check: the square of the representative of class 75 fixes exactly 36 points. -/
theorem fixsq_75 : fixOK (planeL CFSG.KD.Fi24Net.NW) (word 75 ++ word 75) 36 = true := by quickRfl
/-- Boolean fixed-point check: the square of the representative of class 76 fixes exactly 12 points. -/
theorem fixsq_76 : fixOK (planeL CFSG.KD.Fi24Net.NW) (word 76 ++ word 76) 12 = true := by quickRfl

/-- The class representatives `rep 19` and `rep 20` are not conjugate in `J`. -/
theorem nonconj_19_20 : ¬ IsConj (rep 19) (rep 20) :=
  not_isConj_of_sq (nonconj_of_fix_ne_aux (by
    rw [fix_sq 19 fixsq_19, fix_sq 20 fixsq_20]; decide))

/-- The class representatives `rep 20` and `rep 21` are not conjugate in `J`. -/
theorem nonconj_20_21 : ¬ IsConj (rep 20) (rep 21) :=
  not_isConj_of_sq (nonconj_of_fix_ne_aux (by
    rw [fix_sq 20 fixsq_20, fix_sq 21 fixsq_21]; decide))

/-- The class representatives `rep 75` and `rep 76` are not conjugate in `J`. -/
theorem nonconj_75_76 : ¬ IsConj (rep 75) (rep 76) :=
  not_isConj_of_sq (nonconj_of_fix_ne_aux (by
    rw [fix_sq 75 fixsq_75, fix_sq 76 fixsq_76]; decide))

end CFSG.LeanEval.Ore.Fi24D
