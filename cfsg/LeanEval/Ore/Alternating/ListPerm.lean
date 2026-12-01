module

public import Mathlib.GroupTheory.Perm.List

/-!
# `List.formPerm` identities

Algebraic identities for products of cycles `List.formPerm` of overlapping lists (merging, splitting
cycles), used to build the explicit factorisations in the proof of Ore's conjecture for `Aₙ`.
-/

public section

namespace CFSG.LeanEval.Ore.Alt

open Equiv

variable {α : Type*} [DecidableEq α]

/-- `(l1 ++ a :: l2).formPerm = (l1 ++ [a]).formPerm * (a :: l2).formPerm`: a cycle splits at an interior point. -/
theorem formPerm_append_overlap (l1 : List α) (a : α) (l2 : List α) :
    (l1 ++ a :: l2).formPerm = (l1 ++ [a]).formPerm * (a :: l2).formPerm := by
  induction l1 with
  | nil => simp
  | cons x l1 ih =>
    cases l1 with
    | nil => simp [List.formPerm_cons_cons]
    | cons y l1 =>
      simp only [List.cons_append] at ih ⊢
      rw [List.formPerm_cons_cons, ih, List.formPerm_cons_cons, mul_assoc]

/-- `(s :: (M ++ [s])).formPerm = M.formPerm` for duplicate-free `M` not containing `s`. -/
theorem formPerm_merge (l1 : List α) (u v : α) (l2 : List α) :
    (l1 ++ [u]).formPerm * (v :: l2).formPerm
      = (l1 ++ [u, v]).formPerm * (u :: v :: l2).formPerm := by
  rw [List.formPerm_append_pair, List.formPerm_cons_cons]
  simp [mul_assoc]

/-- Merging identity: `(l1 ++ [u]).formPerm * (v :: l2).formPerm = (l1 ++ [u, v]).formPerm * (u :: v :: l2).formPerm`. -/
theorem formPerm_cons_append_self (s : α) (M : List α) (hM : M.Nodup) (hs : s ∉ M) :
    (s :: (M ++ [s])).formPerm = M.formPerm := by
  rcases M.eq_nil_or_concat with rfl | ⟨M0, t, rfl⟩
  · simp [List.formPerm_pair]; rfl
  · simp only [List.concat_eq_append] at hM hs ⊢
    rcases M0 with _ | ⟨u, M0'⟩
    · simp [List.formPerm_pair, Equiv.swap_comm]
    · have h1 : (s :: ((u :: M0') ++ [t] ++ [s])).formPerm
          = swap s u * ((u :: M0') ++ [t] ++ [s]).formPerm := by
        simp only [List.cons_append]
        rw [List.formPerm_cons_cons]
      have h2 : (((u :: M0') ++ [t]) ++ [s]).formPerm
          = ((u :: M0') ++ [t]).formPerm * swap t s := by
        have := List.formPerm_append_pair (u :: M0') t s
        simpa using this
      rw [h1, h2]
      set F := ((u :: M0') ++ [t]).formPerm with hF
      have hFt : F t = u := by
        have := List.formPerm_apply_getLast u (M0' ++ [t])
        simpa [hF] using this
      have hFs : F s = s := List.formPerm_apply_of_notMem hs
      rw [Equiv.mul_swap_eq_swap_mul, hFt, hFs]
      rw [← mul_assoc, Equiv.swap_comm s u, Equiv.swap_mul_self, one_mul]

/-- `((l ++ [c]) ++ L2 ++ [c]).formPerm = (l ++ [c]).formPerm * L2.formPerm` for duplicate-free `L2 ∌ c`. -/
theorem formPerm_split_back (l : List α) (c : α) (L2 : List α) (hL : L2.Nodup) (hc : c ∉ L2) :
    ((l ++ [c]) ++ L2 ++ [c]).formPerm = (l ++ [c]).formPerm * L2.formPerm := by
  have : ((l ++ [c]) ++ L2 ++ [c]) = l ++ c :: (L2 ++ [c]) := by simp
  rw [this, formPerm_append_overlap, formPerm_cons_append_self c L2 hL hc]

end CFSG.LeanEval.Ore.Alt
