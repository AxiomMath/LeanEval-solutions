module

public import LeanEval.Ore.Lie.ExcResidue.MatCover.RCFStatement
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Coeff

/-!
# List model of polynomials over a field

`toPolyL l = ∑ l_i X^i`; `ladd`, `lsmul`, `lmul`, `lpow` are the computable operations.
Used to make polynomials over small finite fields kernel-decidable (field-generic).
-/

public section
noncomputable section
open Polynomial

namespace CFSG.LeanEval.Ore.ExcResidue.PolyL

variable {K : Type} [Field K]

@[expose] def toPolyL : List K → K[X]
  | [] => 0
  | a :: l => C a + X * toPolyL l

@[expose] def ladd : List K → List K → List K
  | [], l => l
  | a :: as, [] => a :: as
  | a :: as, b :: bs => (a + b) :: ladd as bs

@[expose] def lsmul (c : K) (l : List K) : List K := l.map (c * ·)

@[expose] def lmul : List K → List K → List K
  | [], _ => []
  | a :: as, l => ladd (lsmul a l) (0 :: lmul as l)

@[expose] def lpow (l : List K) : ℕ → List K
  | 0 => [1]
  | e + 1 => lmul (lpow l e) l

lemma toPolyL_ladd (l1 l2 : List K) : toPolyL (ladd l1 l2) = toPolyL l1 + toPolyL l2 := by
  induction l1 generalizing l2 with
  | nil => simp [ladd, toPolyL]
  | cons a as ih =>
    cases l2 with
    | nil => simp [ladd, toPolyL]
    | cons b bs => simp only [ladd, toPolyL, ih, C_add]; ring

lemma toPolyL_lsmul (c : K) (l : List K) : toPolyL (lsmul c l) = C c * toPolyL l := by
  induction l with
  | nil => simp [lsmul, toPolyL]
  | cons a as ih =>
    simp only [lsmul, List.map_cons, toPolyL] at ih ⊢
    rw [ih, C_mul]; ring

lemma toPolyL_lmul (l1 l2 : List K) : toPolyL (lmul l1 l2) = toPolyL l1 * toPolyL l2 := by
  induction l1 with
  | nil => simp [lmul, toPolyL]
  | cons a as ih =>
    simp only [lmul, toPolyL_ladd, toPolyL_lsmul, toPolyL, ih, map_zero, add_zero]; ring

lemma toPolyL_lpow (l : List K) (e : ℕ) : toPolyL (lpow l e) = toPolyL l ^ e := by
  induction e with
  | zero => simp [lpow, toPolyL]
  | succ e ih => rw [lpow, toPolyL_lmul, ih, pow_succ]

lemma coeff_toPolyL (l : List K) (j : ℕ) : (toPolyL l).coeff j = l.getD j 0 := by
  induction l generalizing j with
  | nil => simp [toPolyL]
  | cons a as ih =>
    rcases j with _ | j
    · simp [toPolyL, coeff_C_zero]
    · simp [toPolyL, coeff_X_mul, ih, coeff_C]

lemma length_ladd (l1 l2 : List K) : (ladd l1 l2).length = max l1.length l2.length := by
  induction l1 generalizing l2 with
  | nil => simp [ladd]
  | cons a as ih =>
    cases l2 with
    | nil => simp [ladd]
    | cons b bs => simp [ladd, ih]

lemma length_lmul (l1 l2 : List K) (h1 : l1 ≠ []) (h2 : l2 ≠ []) :
    (lmul l1 l2).length = l1.length + l2.length - 1 := by
  induction l1 with
  | nil => exact absurd rfl h1
  | cons a as ih =>
    have hl2 : 0 < l2.length := List.length_pos_of_ne_nil h2
    by_cases has : as = []
    · subst has; simp [lmul, length_ladd, lsmul]; omega
    · have := ih has
      have has0 : 0 < as.length := List.length_pos_of_ne_nil has
      simp only [lmul, length_ladd, lsmul, List.length_map, List.length_cons]
      rw [this]; omega

lemma length_lpow (l : List K) (hl : l ≠ []) (e : ℕ) :
    (lpow l e).length = e * (l.length - 1) + 1 := by
  induction e with
  | zero => simp [lpow]
  | succ e ih =>
    have hne : lpow l e ≠ [] := by
      intro h; rw [h] at ih; simp at ih
    rw [lpow, length_lmul _ _ hne hl, ih]
    have : 0 < l.length := List.length_pos_of_ne_nil hl
    rw [Nat.succ_mul]; omega

lemma natDegree_toPolyL (l : List K) (hl : l ≠ []) (hlast : l.getLast hl ≠ 0) :
    (toPolyL l).natDegree = l.length - 1 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [coeff_toPolyL, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    rfl
  · rw [coeff_toPolyL, List.getD_eq_getElem?_getD]
    have : l.length - 1 < l.length := by have := List.length_pos_of_ne_nil hl; omega
    rw [List.getElem?_eq_getElem this]
    simpa [List.getLast_eq_getElem] using hlast

/-- Entry formula of a companion matrix on plain naturals. -/
@[expose] def cmEntry (d : ℕ) (c : ℕ → K) (i j : ℕ) : K :=
  (if i = j + 1 then 1 else 0) + (if j + 1 = d then -c i else 0)

lemma compMat_eq_cmEntry (f : K[X]) (a b : Fin f.natDegree) :
    compMat f a b = cmEntry f.natDegree f.coeff a b := rfl

end CFSG.LeanEval.Ore.ExcResidue.PolyL
