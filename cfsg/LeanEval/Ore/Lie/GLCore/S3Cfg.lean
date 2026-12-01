module

public import LeanEval.Ore.Lie.GLCore.S3Data5
public import LeanEval.Ore.Lie.RCF.Basic

/-!
Enumeration of the block lists of total length 5 over `ZMod 3` and the kernel-checked table.
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Matrix

/-- all lists of length `d` over `ZMod 3` -/
@[expose] def vecsOf : ℕ → List (List (ZMod 3))
  | 0 => [[]]
  | d + 1 => (vecsOf d).flatMap fun v => [0, 1, 2].map fun x => x :: v

theorem mem_vecsOf : ∀ c : List (ZMod 3), c ∈ vecsOf c.length := by
  intro c
  induction c with
  | nil => simp [vecsOf]
  | cons x c ih =>
    simp only [List.length_cons, vecsOf, List.mem_flatMap, List.mem_map]
    refine ⟨c, ih, x, ?_, rfl⟩
    have : ∀ y : ZMod 3, y = 0 ∨ y = 1 ∨ y = 2 := by decide
    rcases this x with h | h | h <;> simp [h]

/-- block lists of total length `m`, with a fuel parameter -/
@[expose] def cfgsF : ℕ → ℕ → List (List (List (ZMod 3)))
  | 0, m => if m = 0 then [[]] else []
  | f + 1, m =>
    if m = 0 then [[]] else
      (List.range m).flatMap fun d => (vecsOf (d + 1)).flatMap fun c =>
        (cfgsF f (m - (d + 1))).map fun L => c :: L

theorem mem_cfgsF : ∀ (f m : ℕ) (L : List (List (ZMod 3))), (∀ c ∈ L, c ≠ []) →
    (L.map List.length).sum = m → m ≤ f → L ∈ cfgsF f m := by
  intro f
  induction f with
  | zero =>
    intro m L hne hs hm
    have hm0 : m = 0 := by omega
    subst hm0
    cases L with
    | nil => simp [cfgsF]
    | cons c L =>
      exfalso
      have := hne c (List.mem_cons_self ..)
      have hc : c.length = 0 := by
        simp only [List.map_cons, List.sum_cons] at hs; omega
      exact this (List.length_eq_zero_iff.1 hc)
  | succ f ih =>
    intro m L hne hs hm
    by_cases hm0 : m = 0
    · subst hm0
      cases L with
      | nil => simp [cfgsF]
      | cons c L =>
        exfalso
        have := hne c (List.mem_cons_self ..)
        have hc : c.length = 0 := by
          simp only [List.map_cons, List.sum_cons] at hs; omega
        exact this (List.length_eq_zero_iff.1 hc)
    · cases L with
      | nil => simp only [List.map_nil, List.sum_nil] at hs; omega
      | cons c L =>
        have hc := hne c (List.mem_cons_self ..)
        have hlen : 0 < c.length := List.length_pos_iff.2 hc
        have hs' : c.length + (L.map List.length).sum = m := by
          simp only [List.map_cons, List.sum_cons] at hs; exact hs
        have hL := ih (m - c.length) L (fun x hx => hne x (List.mem_cons_of_mem _ hx)) (by omega)
          (by omega)
        simp only [cfgsF, if_neg hm0, List.mem_flatMap, List.mem_range, List.mem_map]
        refine ⟨c.length - 1, by omega, c, ?_, L, ?_, rfl⟩
        · have : c.length - 1 + 1 = c.length := by omega
          rw [this]; exact mem_vecsOf c
        · have : m - (c.length - 1 + 1) = m - c.length := by omega
          rw [this]; exact hL

end CFSG.LeanEval.Ore.GLCore
