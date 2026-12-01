module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryFourierSums
import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryTwoAdic

set_option maxSynthPendingDepth 3

@[expose] public section
namespace DirichletWeylBound.BoundaryRamanujan
open Complex BoundaryFourierSums

/-- At prime modulus the principal-character Gauss sum includes its zero-frequency exception. -/
theorem prime {p : ℕ} [Fact p.Prime] (k : ZMod p) :
    ramanujan k = (if k = 0 then (p : ℂ) else 0) - 1 := by
  have h : ramanujan k + 1 = ∑ d : ZMod p, ZMod.stdAddChar (-(k*d)) := by
    have h0 : ZMod.stdAddChar (-(k*(0 : ZMod p))) = (1 : ℂ) := by simp
    rw [← h0, ← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod p))]
    congr 1
    unfold ramanujan
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod p))]
    simp only [isUnit_iff_ne_zero, ne_eq, not_true_eq_false, ite_false, add_zero]
    apply Finset.sum_congr rfl
    intro d hd
    rw [ite_eq_left (Finset.ne_of_mem_erase hd)]
  rw [additive_sum] at h
  exact eq_sub_of_add_eq h

/-- The genuine modulus-four Ramanujan sum, including its nonzero even frequency. -/
theorem four (k : ZMod 4) :
    ramanujan k = if k = 0 then 2 else if k = 2 then -2 else 0 := by
  have h2 : ZMod.stdAddChar (2 : ZMod 4) = (-1 : ℂ) := by
    rw [show (2 : ZMod 4) = ((2 : ℤ) : ZMod 4) by rfl, ZMod.stdAddChar_coe]
    rw [show 2 * (↑Real.pi : ℂ) * I * (2 : ℤ) / (4 : ℕ) = ↑Real.pi * I by norm_num; ring]
    exact Complex.exp_pi_mul_I
  have h13 : ZMod.stdAddChar (1 : ZMod 4) + ZMod.stdAddChar (3 : ZMod 4) = (0 : ℂ) := by
    rw [show (3 : ZMod 4) = 1 + 2 by decide, AddChar.map_add_eq_mul, h2]
    ring
  have h : ramanujan k = ZMod.stdAddChar (-(k*1)) + ZMod.stdAddChar (-(k*3)) := by
    unfold ramanujan
    have hu : (Finset.univ : Finset (ZMod 4)) = {0,1,2,3} := by decide +kernel
    rw [hu]
    rw [Finset.sum_insert (by decide +kernel), Finset.sum_insert (by decide +kernel),
      Finset.sum_insert (by decide +kernel), Finset.sum_singleton]
    simp only [show ¬IsUnit (0 : ZMod 4) by decide +kernel,
      show IsUnit (1 : ZMod 4) by decide +kernel,
      show ¬IsUnit (2 : ZMod 4) by decide +kernel,
      show IsUnit (3 : ZMod 4) by decide +kernel, ite_false, ite_true, zero_add]
  rw [h]
  have hk : ∀ k : ZMod 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide +kernel
  rcases hk k with rfl | rfl | rfl | rfl
  · simp; norm_num
  · simp only [show -(1*1 : ZMod 4) = 3 by decide +kernel,
      show -(1*3 : ZMod 4) = 1 by decide +kernel,
      show (1 : ZMod 4) ≠ 0 by decide +kernel,
      show (1 : ZMod 4) ≠ 2 by decide +kernel, ite_false]
    simpa [add_comm] using h13
  · simp only [show -(2*1 : ZMod 4) = 2 by decide +kernel,
      show -(2*3 : ZMod 4) = 2 by decide +kernel,
      show (2 : ZMod 4) ≠ 0 by decide +kernel, ite_false, ite_true, h2]
    ring
  · simp only [show -(3*1 : ZMod 4) = 1 by decide +kernel,
      show -(3*3 : ZMod 4) = 3 by decide +kernel,
      show (3 : ZMod 4) ≠ 0 by decide +kernel,
      show (3 : ZMod 4) ≠ 2 by decide +kernel, ite_false]
    exact h13
/-- Signed integral frequencies give the exact two-adic normalized Ramanujan factor. -/
theorem four_int (k : ℤ) :
    ramanujan (-(k : ZMod 4)) / 4 =
      if (4 : ℤ) ∣ k then (1/2 : ℂ) else if (2 : ℤ) ∣ k then -1/2 else 0 := by
  rw [four]
  have h0 : -(k : ZMod 4) = 0 ↔ (4 : ℤ) ∣ k := by
    simp only [neg_eq_zero, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_ofNat]
  have h2 : -(k : ZMod 4) = 2 ↔ (2 : ℤ) ∣ k ∧ ¬(4 : ℤ) ∣ k := by
    simpa only [Int.cast_neg, dvd_neg] using BoundaryTwoAdic.middle_int_iff (-k)
  simp only [h0,h2]
  by_cases h4 : (4 : ℤ) ∣ k <;> by_cases h2 : (2 : ℤ) ∣ k <;> simp [h4,h2] <;> norm_num

/-- Prime principal-character shifted Gauss factor at every integral frequency. -/
theorem prime_gauss {p : ℕ} [Fact p.Prime] (k : ℤ) :
    gaussSum (1 : DirichletCharacter ℂ p) (ZMod.stdAddChar.mulShift (k : ZMod p)) /
      (p : ℂ) = if (p : ℤ) ∣ k then ((p : ℂ)-1)/p else -1/p := by
  have h := ramanujan_eq_gauss (-(k : ZMod p))
  simp only [neg_neg] at h
  rw [← h, prime]
  simp only [neg_eq_zero, ZMod.intCast_zmod_eq_zero_iff_dvd]
  by_cases hp : (p : ℤ) ∣ k <;> simp [hp]
end DirichletWeylBound.BoundaryRamanujan
