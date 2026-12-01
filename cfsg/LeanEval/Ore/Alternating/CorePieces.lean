module

public import LeanEval.Ore.Alternating.Core

/-!
# Core pieces for odd cycles and pairs of cycles

Explicit `Core` configurations for a single odd cycle and for a pair of cycles, from which the
factorisations of `Alt.Pieces` are built (Ore 1951).
-/

public section

namespace CFSG.LeanEval.Ore.Alt

open Equiv Equiv.Perm

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- The cycle through `x :: l` equals the cycle through `l ++ [x]` (rotation). -/
theorem formPerm_cons_eq_append {x : α} {l : List α} (h : (x :: l).Nodup) :
    (x :: l).formPerm = (l ++ [x]).formPerm := by
  have := List.formPerm_rotate_one (x :: l) h
  simpa using this.symm

/-- A single cycle of odd length `2i+1`, written in the form `x :: (t ++ a :: v :: w)` with `|t| = |w|`, is a `Core` configuration. -/
theorem core_odd {π : Perm α} (x a v : α) (t w : List α)
    (hnd : (x :: (t ++ a :: v :: w)).Nodup) (hlen : t.length = w.length)
    (hπ : π = (x :: (t ++ a :: v :: w)).formPerm)
    (hs : ∀ y ∈ x :: (t ++ a :: v :: w), π y ≠ y) :
    Core π (t ++ [a]) x v (w ++ [a]) := by
  have hnd' := hnd
  simp only [List.nodup_cons, List.nodup_append, List.mem_append, List.mem_cons,
    List.mem_singleton, List.not_mem_nil, List.nodup_nil, List.mem_nil_iff] at hnd'
  have hA : (x :: (t ++ [a])).Nodup := by
    refine List.Nodup.sublist ?_ hnd
    simp
  have hB : (a :: v :: w).Nodup := by
    refine List.Nodup.sublist ?_ hnd
    simp
  refine ⟨?_, ?_, ?_, ?_, by simp [hlen], by simp, ?_, ?_⟩
  · simp only [List.nodup_append, List.nodup_cons, List.mem_append, List.mem_cons,
      List.mem_singleton, List.not_mem_nil, List.nodup_nil] at hA ⊢
    grind
  · simp only [List.nodup_append, List.nodup_cons, List.mem_append, List.mem_cons,
      List.mem_singleton, List.not_mem_nil, List.nodup_nil] at hB ⊢
    grind
  · simp only [List.mem_append, List.mem_cons, List.mem_singleton]
    grind
  · simp only [List.mem_append, List.mem_cons, List.mem_singleton]
    grind
  · have h1 : (x :: (t ++ a :: v :: w)) = (x :: (t ++ [a])) ++ v :: w := by simp
    have h2 : (x :: (t ++ a :: v :: w)) = (x :: t) ++ a :: v :: w := by simp
    have e1 : ((x :: t) ++ [a]) = x :: (t ++ [a]) := by simp
    rw [hπ, h2, formPerm_append_overlap, e1, formPerm_cons_eq_append hA,
      formPerm_cons_eq_append hB]
    simp
  · intro y hy
    exact hs y (by simp at hy ⊢; tauto)

/-- The product of two disjoint cycles of lengths `2i` and `2j`, written in a suitable list form, gives a `Core` configuration. -/
theorem core_pair {π : Perm α} (x : α) (m1 : List α) (c : α) (q : List α) (e v : α)
    (r' : List α)
    (hnd : (((x :: m1) ++ [c]) ++ (q ++ e :: v :: r')).Nodup)
    (hlen : r'.length = m1.length + q.length)
    (hπ : π = ((x :: m1) ++ [c]).formPerm * (q ++ e :: v :: r').formPerm)
    (hs : ∀ y ∈ ((x :: m1) ++ [c]) ++ (q ++ e :: v :: r'), π y ≠ y) :
    Core π ((m1 ++ c :: q) ++ [e]) x v (r' ++ [c, e]) := by
  have hnd' := hnd
  simp only [List.nodup_cons, List.nodup_append, List.mem_append, List.mem_cons,
    List.mem_singleton, List.not_mem_nil, List.nodup_nil, List.mem_nil_iff] at hnd'
  have hA : (x :: ((m1 ++ c :: q) ++ [e])).Nodup := by
    refine List.Nodup.sublist ?_ hnd
    have h : (x :: ((m1 ++ c :: q) ++ [e])) = (x :: m1 ++ [c]) ++ (q ++ [e]) := by simp
    rw [h]
    exact List.Sublist.append (List.Sublist.refl _) (List.Sublist.append (List.Sublist.refl _) (by simp))
  have hB : (e :: v :: (r' ++ [c])).Nodup := by
    simp only [List.nodup_append, List.nodup_cons, List.mem_append, List.mem_cons,
      List.mem_singleton, List.not_mem_nil, List.nodup_nil] at hnd' ⊢
    grind
  refine ⟨?_, ?_, ?_, ?_, by simp [hlen]; omega, by simp, ?_, ?_⟩
  · simp only [List.nodup_append, List.nodup_cons, List.mem_append, List.mem_cons,
      List.mem_singleton, List.not_mem_nil, List.nodup_nil] at hA ⊢
    grind
  · simp only [List.nodup_append, List.nodup_cons, List.mem_append, List.mem_cons,
      List.mem_singleton, List.not_mem_nil, List.nodup_nil] at hnd' ⊢
    grind
  · simp only [List.mem_append, List.mem_cons, List.mem_singleton]
    grind
  · simp only [List.mem_append, List.mem_cons, List.mem_singleton]
    grind
  · have hL2 : (q ++ e :: v :: r').Nodup :=
      (List.nodup_append.1 hnd).2.1
    have hc : c ∉ q ++ e :: v :: r' := by
      simp only [List.mem_append, List.mem_cons]
      grind
    have h1 := formPerm_split_back (x :: m1) c (q ++ e :: v :: r') hL2 hc
    have h2 : ((x :: m1) ++ [c]) ++ (q ++ e :: v :: r') ++ [c]
        = (x :: (m1 ++ c :: q)) ++ e :: (v :: (r' ++ [c])) := by simp
    have h3 : (x :: (m1 ++ c :: q)) ++ [e] = x :: ((m1 ++ c :: q) ++ [e]) := by simp
    rw [hπ, ← h1, h2, formPerm_append_overlap, h3, formPerm_cons_eq_append hA]
    have := formPerm_cons_eq_append hB
    simp only [List.cons_append] at this ⊢
    rw [this]
    simp
  · intro y hy
    exact hs y (by simp at hy ⊢; grind)

end CFSG.LeanEval.Ore.Alt
