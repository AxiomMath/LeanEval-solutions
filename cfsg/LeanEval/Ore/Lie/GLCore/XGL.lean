module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# GLCore: order bounds for `GL_d(𝔽_q)`

The order `glOrd q d = ∏ …` of `GL_d(𝔽_q)` (`glOrd_succ`) and lower bounds `2 q^{d²-d} ≤ glOrd q d` (`glOrd_step`, `glOrd_two`, `glOrd_lower`) used in the counting arguments.
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

/-- Order of `GL_d(𝔽_q)`, as a product. -/
@[expose] def glOrd (q d : ℕ) : ℕ := ∏ i : Fin d, (q ^ d - q ^ (i : ℕ))

theorem glOrd_succ (q d : ℕ) : glOrd q (d + 1) = q ^ d * (q ^ (d + 1) - 1) * glOrd q d := by
  unfold glOrd
  rw [Fin.prod_univ_succ]
  have : ∀ i : Fin d, q ^ (d + 1) - q ^ ((i.succ : Fin (d + 1)) : ℕ) = q * (q ^ d - q ^ (i : ℕ)) := by
    intro i
    simp only [Fin.val_succ, pow_succ, Nat.mul_sub]
    ring_nf
  simp only [this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp
  ring

theorem glOrd_step (q d : ℕ) (hq : 2 ≤ q) (hd : 1 ≤ d) (h : 2 * q ^ (d * d - d) ≤ glOrd q d) :
    2 * q ^ ((d + 1) * (d + 1) - (d + 1)) ≤ glOrd q (d + 1) := by
  rw [glOrd_succ]
  have h1 : q ^ d ≤ q ^ (d + 1) - 1 := by
    have : q ^ (d + 1) = q * q ^ d := by ring
    have hp : 1 ≤ q ^ d := Nat.one_le_pow _ _ (by omega)
    nlinarith [Nat.sub_add_cancel (show 1 ≤ q ^ (d + 1) by nlinarith)]
  have h2 : (d + 1) * (d + 1) - (d + 1) = (d * d - d) + d + d := by
    have : d ≤ d * d := Nat.le_mul_self d
    zify [this, show d + 1 ≤ (d + 1) * (d + 1) from Nat.le_mul_self _]
    ring
  rw [h2, pow_add, pow_add]
  calc 2 * (q ^ (d * d - d) * q ^ d * q ^ d) = (q ^ d * q ^ d) * (2 * q ^ (d * d - d)) := by ring
    _ ≤ (q ^ d * (q ^ (d + 1) - 1)) * glOrd q d := Nat.mul_le_mul (Nat.mul_le_mul le_rfl h1) h
    _ = _ := by ring

theorem glOrd_two_three : 2 * 2 ^ (3 * 3 - 3) ≤ glOrd 2 3 := by
  simp [glOrd, Fin.prod_univ_succ]

theorem glOrd_two (q : ℕ) (hq : 3 ≤ q) : 2 * q ^ (2 * 2 - 2) ≤ glOrd q 2 := by
  simp only [glOrd, Fin.prod_univ_succ, Fin.prod_univ_zero]
  simp
  have h1 : q ≤ q ^ 2 - 1 := by nlinarith [Nat.sub_add_cancel (show 1 ≤ q ^ 2 by nlinarith)]
  have h2 : 2 * q ≤ q ^ 2 - q := by
    have : q ^ 2 = q * q := by ring
    rw [this]; zify [show q ≤ q * q by nlinarith]; nlinarith
  calc 2 * q ^ 2 = q * (2 * q) := by ring
    _ ≤ _ := Nat.mul_le_mul h1 h2

theorem glOrd_lower (q d : ℕ) (hq : 2 ≤ q) (hd : 2 ≤ d) (hqd : ¬ (q = 2 ∧ d = 2)) :
    2 * q ^ (d * d - d) ≤ glOrd q d := by
  by_cases h3 : 3 ≤ q
  · induction d, hd using Nat.le_induction with
    | base => exact glOrd_two q h3
    | succ n hn ih => exact glOrd_step q n hq (by omega) (ih (by omega))
  · have hq2 : q = 2 := by omega
    subst hq2
    have hd3 : 3 ≤ d := by omega
    induction d, hd3 using Nat.le_induction with
    | base => exact glOrd_two_three
    | succ n hn ih => exact glOrd_step 2 n hq (by omega) (ih (by omega) (by omega))

end CFSG.LeanEval.Ore.GLCore
