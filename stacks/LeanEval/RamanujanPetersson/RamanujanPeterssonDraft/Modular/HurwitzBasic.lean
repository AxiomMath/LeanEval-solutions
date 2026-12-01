module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Basic

set_option maxSynthPendingDepth 3

/-!
# Basic facts about `hurwitz`
-/

@[expose] public section

namespace RamanujanPetersson

theorem hurwitz_of_neg {N : ℤ} (hN : N < 0) : hurwitz N = 0 := by
  unfold hurwitz
  rw [if_neg hN.ne]
  apply Finset.sum_eq_zero
  intro x hx
  exfalso
  have := (Finset.mem_filter.1 hx).1
  simp only [Finset.mem_product, Finset.mem_Icc] at this
  omega

theorem hurwitz_three : hurwitz 3 = 1 / 3 := by
  unfold hurwitz; decide +kernel

theorem hurwitz_four : hurwitz 4 = 1 / 2 := by
  unfold hurwitz; decide +kernel

theorem hurwitz_seven : hurwitz 7 = 1 := by
  unfold hurwitz; decide +kernel

theorem hurwitz_eight : hurwitz 8 = 1 := by
  unfold hurwitz; decide +kernel

theorem hurwitz_twelve : hurwitz 12 = 4 / 3 := by
  unfold hurwitz; decide +kernel

theorem hurwitz_fifteen : hurwitz 15 = 2 := by
  unfold hurwitz; decide +kernel

theorem hurwitz_twentythree : hurwitz 23 = 3 := by
  unfold hurwitz; decide +kernel

end RamanujanPetersson
