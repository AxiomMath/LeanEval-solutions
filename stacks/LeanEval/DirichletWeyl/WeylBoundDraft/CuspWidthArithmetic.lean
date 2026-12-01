module

public import LeanEval.DirichletWeyl.WeylBoundDraft.KloostermanCosets
public import Mathlib.Data.Int.GCD

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CuspWidthArithmetic
open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup KloostermanCosets
open scoped MatrixGroups

/-- The exact conjugated integral translation. -/
def conjugateTranslation (σ : SL2) (n : ℤ) : SL2 := σ * translation n * σ⁻¹

theorem conjugate_matrix (σ : SL2) (n : ℤ) :
    (conjugateTranslation σ n).val =
      !![1-σ 0 0*σ 1 0*n, (σ 0 0)^2*n; -(σ 1 0)^2*n, 1+σ 0 0*σ 1 0*n] := by
  have hd : σ 0 0 * σ 1 1 - σ 0 1 * σ 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using σ.property
  rw [conjugateTranslation, SL2_inv_expl]
  change (σ.val * !![1,n;0,1] * !![σ 1 1,-σ 0 1; -σ 1 0,σ 0 0]) = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith [hd]

/-- Width expressed without any coprimality assumption on the cusp's denominator. -/
def width (q : ℕ) (σ : SL2) : ℕ := q / Int.gcd (q:ℤ) ((σ 1 0)^2)

theorem width_formula (q : ℕ) (σ : SL2) :
    width q σ = q / Nat.gcd q ((σ 1 0).natAbs^2) := by
  simp only [width, Int.gcd_eq_natAbs, Int.natAbs_natCast, Int.natAbs_pow]

theorem width_pos (q : ℕ) [NeZero q] (σ : SL2) : 0 < width q σ := by
  simpa only [width, Int.natAbs_natCast] using
    Int.natAbs_div_gcd_pos_of_ne_zero_left ((σ 1 0)^2 : ℤ)
      (by exact_mod_cast (NeZero.ne q) : (q:ℤ) ≠ 0)

/-- The exact gcd cancellation needed for integral translation periods. -/
theorem width_dvd_iff (q : ℕ) [NeZero q] (σ : SL2) (n : ℤ) :
    (width q σ : ℤ) ∣ n ↔ (q:ℤ) ∣ (σ 1 0)^2 * n := by
  let c : ℤ := (σ 1 0)^2
  let d : ℕ := Int.gcd (q:ℤ) c
  have hd : (d:ℤ) ∣ (q:ℤ) := Int.gcd_dvd_left _ _
  have hn : (d:ℤ) ≠ 0 := by
    intro h
    have hz : (q:ℤ) = 0 := by simpa only [h, zero_dvd_iff] using hd
    exact (by exact_mod_cast (NeZero.ne q) : (q:ℤ) ≠ 0) hz
  change ((q / d : ℕ) : ℤ) ∣ n ↔ (q:ℤ) ∣ c*n
  rw [Int.natCast_ediv, Int.ediv_dvd_iff_dvd_mul hd hn]
  constructor
  · intro h
    exact h.trans (mul_dvd_mul (Int.gcd_dvd_right (q:ℤ) c) (dvd_refl n))
  · intro h
    rw [show (d:ℤ) = (q:ℤ) * Int.gcdA (q:ℤ) c + c * Int.gcdB (q:ℤ) c from Int.gcd_eq_gcd_ab _ _, add_mul]
    exact dvd_add (by simpa only [mul_assoc] using dvd_mul_right (q:ℤ) (Int.gcdA (q:ℤ) c * n))
      (by simpa only [mul_assoc, mul_comm, mul_left_comm] using dvd_mul_of_dvd_left h (Int.gcdB (q:ℤ) c))

/-- Membership in the actual congruence subgroup is precisely divisibility by the width. -/
theorem conjugate_mem_iff (q : ℕ) [NeZero q] (σ : SL2) (n : ℤ) :
    conjugateTranslation σ n ∈ Gamma0 q ↔ (width q σ : ℤ) ∣ n := by
  rw [Gamma0_mem]
  rw [conjugate_matrix]
  simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, neg_mul, dvd_neg, width_dvd_iff]

/-- No smaller positive integral translation fixes this cusp inside Gamma0. -/
theorem width_minimal (q : ℕ) [NeZero q] (σ : SL2) (n : ℤ) (hn : 0 < n)
    (h : conjugateTranslation σ n ∈ Gamma0 q) : (width q σ : ℤ) ≤ n :=
  Int.le_of_dvd hn ((conjugate_mem_iff q σ n).mp h)

end DirichletWeylBound.CuspWidthArithmetic
