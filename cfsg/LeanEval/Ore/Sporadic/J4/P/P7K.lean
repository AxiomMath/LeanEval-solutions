module

public import LeanEval.Ore.Sporadic.J4.P.WordChk
public import LeanEval.Ore.Sporadic.J4.P.P7Data
import CFSG.Certificates.Kernel.Common.Harness

/-!
# J4-P, `p = 7`: the kernel-checked relations
-/

public section

namespace CFSG.LeanEval.Ore.J4P

open CFSG.Sporadic.J4 CFSG.Sporadic.J4.QT

/-- the element of `J` given by a word in the letters of `Hj` -/
@[expose] noncomputable def elt (w : List Int) : J := wordProd xJ w

theorem elt_append (a b : List Int) : elt (a ++ b) = elt a * elt b :=
  CFSG.Sporadic.J4.QT2A.wordProd_append xJ a b

theorem elt_nil : elt [] = 1 := rfl

theorem elt_replicate (a : ℕ) (w : List Int) : elt (List.replicate a w).flatten = elt w ^ a := by
  induction a with
  | zero => rfl
  | succ a ih => rw [List.replicate_succ, List.flatten_cons, elt_append, ih, pow_succ']

@[expose] noncomputable def t7 : J := elt tw
@[expose] noncomputable def n7 : J := elt nw
@[expose] noncomputable def c3 : J := elt c3w
@[expose] noncomputable def r7 : J := elt rw7
@[expose] noncomputable def s7 : J := elt sw

theorem t7_pow : t7 ^ 7 = 1 := by
  have h := word_eq_of_beq (w₁ := (List.replicate 7 tw).flatten) (w₂ := []) (by quickRfl)
  have h' : elt (List.replicate 7 tw).flatten = elt [] := h
  rwa [elt_replicate] at h'

theorem t7_ne : t7 ≠ 1 := word_ne_of_beq (w₁ := tw) (w₂ := []) (by quickRfl)

theorem n7_conj : n7 * t7 = t7 ^ 2 * n7 := by
  have h := word_eq_of_beq (w₁ := nw ++ tw) (w₂ := (List.replicate 2 tw).flatten ++ nw) (by quickRfl)
  have h' : elt (nw ++ tw) = elt ((List.replicate 2 tw).flatten ++ nw) := h
  rwa [elt_append, elt_append, elt_replicate] at h'

theorem c3_pow : c3 ^ 3 = 1 := by
  have h := word_eq_of_beq (w₁ := (List.replicate 3 c3w).flatten) (w₂ := []) (by quickRfl)
  have h' : elt (List.replicate 3 c3w).flatten = elt [] := h
  rwa [elt_replicate] at h'

theorem c3_ne : c3 ≠ 1 := word_ne_of_beq (w₁ := c3w) (w₂ := []) (by quickRfl)

theorem c3_comm : t7 * c3 = c3 * t7 := by
  have h := word_eq_of_beq (w₁ := tw ++ c3w) (w₂ := c3w ++ tw) (by quickRfl)
  have h' : elt (tw ++ c3w) = elt (c3w ++ tw) := h
  rwa [elt_append, elt_append] at h'

theorem r7_pow : r7 ^ 4 = 1 := by
  have h := word_eq_of_beq (w₁ := (List.replicate 4 rw7).flatten) (w₂ := []) (by quickRfl)
  have h' : elt (List.replicate 4 rw7).flatten = elt [] := h
  rwa [elt_replicate] at h'

theorem r7_sq_ne : r7 ^ 2 ≠ 1 := by
  have h := word_ne_of_beq (w₁ := (List.replicate 2 rw7).flatten) (w₂ := []) (by quickRfl)
  have h' : elt (List.replicate 2 rw7).flatten ≠ elt [] := h
  rwa [elt_replicate] at h'

theorem s7_sq : s7 * s7 = 1 := by
  have h := word_eq_of_beq (w₁ := sw ++ sw) (w₂ := []) (by quickRfl)
  have h' : elt (sw ++ sw) = elt [] := h
  rwa [elt_append] at h'

theorem sr7 : s7 * r7 = r7 ^ 3 * s7 := by
  have h := word_eq_of_beq (w₁ := sw ++ rw7) (w₂ := (List.replicate 3 rw7).flatten ++ sw) (by quickRfl)
  have h' : elt (sw ++ rw7) = elt ((List.replicate 3 rw7).flatten ++ sw) := h
  rwa [elt_append, elt_append, elt_replicate] at h'

theorem r7_comm : t7 * r7 = r7 * t7 := by
  have h := word_eq_of_beq (w₁ := tw ++ rw7) (w₂ := rw7 ++ tw) (by quickRfl)
  have h' : elt (tw ++ rw7) = elt (rw7 ++ tw) := h
  rwa [elt_append, elt_append] at h'

theorem s7_comm : t7 * s7 = s7 * t7 := by
  have h := word_eq_of_beq (w₁ := tw ++ sw) (w₂ := sw ++ tw) (by quickRfl)
  have h' : elt (tw ++ sw) = elt (sw ++ tw) := h
  rwa [elt_append, elt_append] at h'

end CFSG.LeanEval.Ore.J4P
