module

public import LeanEval.Ore.Lie.PSL.SmallField.F3.ZDefs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.FieldTheory.Finite.Basic

public section

namespace CFSG.LeanEval.Ore.F3

open Matrix Polynomial

variable {K : Type*} [Field K]

/-- two `ClsZ` matrices are `GL`-conjugate -/
theorem clsZ_conj {m : ℕ} {B E : Matrix (Fin m) (Fin m) K} (hB : ClsZ B) (hE : ClsZ E) :
    ∃ P : (Matrix (Fin m) (Fin m) K)ˣ, E = (P : Matrix (Fin m) (Fin m) K) * B *
      (↑P⁻¹ : Matrix (Fin m) (Fin m) K) := by
  obtain ⟨hB1, v, hv⟩ := hB
  obtain ⟨hE1, w, hw⟩ := hE
  exact CFSG.LeanEval.Ore.exists_conj_of_cyclic B E v w hv hw (hB1.trans hE1.symm)

theorem clsZ_det {m : ℕ} (hm : 2 ≤ m) {B : Matrix (Fin m) (Fin m) K} (hB : ClsZ B) : B.det = 1 := by
  obtain ⟨h1, -⟩ := hB
  rw [Matrix.det_eq_sign_charpoly_coeff, Fintype.card_fin, Polynomial.coeff_zero_eq_eval_zero, h1]
  simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_one, eval_add]
  have : (-1 : K) ^ m * ((0 - 1) ^ (m - 2) * (0 ^ 2 + 1)) = 1 := by
    obtain ⟨t, rfl⟩ : ∃ t, m = t + 2 := ⟨m - 2, by omega⟩
    simp only [Nat.add_sub_cancel, zero_sub, pow_add]
    have h2 : ((-1 : K) ^ t) * ((-1) ^ t) = 1 := by rw [← mul_pow]; simp
    calc (-1 : K) ^ t * (-1) ^ 2 * ((-1) ^ t * (0 ^ 2 + 1)) = ((-1 : K) ^ t * (-1) ^ t) * ((-1) ^ 2 * (0 ^ 2 + 1)) := by ring
      _ = 1 := by rw [h2]; norm_num
  exact this

theorem charpoly_neg_one_eval {m : ℕ} (hK : Nat.card K = 3) [Finite K] (hm : 2 ≤ m)
    {D : Matrix (Fin m) (Fin m) K} (hD : ClsZ D) : (1 + D).det = (-1) ^ (m + 1) := by
  haveI := Fintype.ofFinite K
  have h3 : (3 : K) = 0 := by
    have := FiniteField.cast_card_eq_zero K
    rwa [← Nat.card_eq_fintype_card, hK] at this
  have hev := Matrix.eval_charpoly D (-1)
  rw [hD.1] at hev
  simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_one, eval_add] at hev
  have e1 : (Matrix.scalar (Fin m) (-1 : K) - D) = -(1 + D) := by
    have : (Matrix.scalar (Fin m) (-1 : K)) = -1 := by
      rw [map_neg, map_one]
    rw [this, neg_add']
  rw [e1, Matrix.det_neg, Fintype.card_fin] at hev
  have h2 : (-1 - 1 : K) = 1 := by linear_combination (-1 : K) * h3 + 0
  rw [h2, one_pow, one_mul] at hev
  have h4 : ((-1 : K) ^ 2 + 1) = -1 := by linear_combination h3
  rw [h4] at hev
  -- hev : (-1)^m * det (1 + D) = -1
  have hu : ((-1 : K) ^ m) * ((-1) ^ m) = 1 := by rw [← mul_pow]; simp
  calc (1 + D).det = ((-1 : K) ^ m * (-1) ^ m) * (1 + D).det := by rw [hu, one_mul]
    _ = (-1 : K) ^ m * (((-1 : K)) ^ m * (1 + D).det) := by rw [mul_assoc]
    _ = (-1 : K) ^ (m + 1) := by rw [hev.symm, pow_succ]

theorem clsZ_centralizer_det (hK : Nat.card K = 3) [Finite K] {m : ℕ} (hm : 3 ≤ m)
    {D : Matrix (Fin m) (Fin m) K} (hD : ClsZ D) (c : Kˣ) :
    ∃ Z : Matrix.GeneralLinearGroup (Fin m) K,
      (Z : Matrix (Fin m) (Fin m) K) * D = D * (Z : Matrix (Fin m) (Fin m) K) ∧
        Matrix.GeneralLinearGroup.det Z = c := by
  haveI := Fintype.ofFinite K
  have h3 : (3 : K) = 0 := by
    have := FiniteField.cast_card_eq_zero K
    rwa [← Nat.card_eq_fintype_card, hK] at this
  have hc : (c : K) = 1 ∨ (c : K) = -1 := by
    have hcard : Nat.card Kˣ = 2 := by rw [Nat.card_units, hK]
    have h2 : (c : K) ^ 2 = 1 := by
      have := pow_card_eq_one' (G := Kˣ) (x := c); rw [hcard] at this
      exact congrArg Units.val this
    have : ((c : K) - 1) * ((c : K) + 1) = 0 := by linear_combination h2
    rcases mul_eq_zero.1 this with h | h
    · left; exact sub_eq_zero.1 h
    · right; exact eq_neg_of_add_eq_zero_left h
  rcases hc with h1 | h1
  · refine ⟨1, by simp, ?_⟩
    ext; simp [h1]
  · by_cases hev : Even m
    · -- Z = 1 + D, det = (-1)^(m+1) = -1
      have hdet : (1 + D).det = -1 := by
        rw [charpoly_neg_one_eval hK (by omega) hD]; exact hev.add_one.neg_one_pow
      have hu : IsUnit (1 + D) := (Matrix.isUnit_iff_isUnit_det _).2 (by rw [hdet]; exact isUnit_one.neg)
      refine ⟨hu.unit, ?_, ?_⟩
      · show (1 + D) * D = D * (1 + D)
        rw [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
      · ext; simp [Matrix.GeneralLinearGroup.val_det_apply, hdet, h1]
    · have hodd : Odd m := Nat.not_even_iff_odd.1 hev
      have hdet : (-1 : Matrix (Fin m) (Fin m) K).det = -1 := by
        rw [Matrix.det_neg, Matrix.det_one, Fintype.card_fin]; simpa using hodd.neg_one_pow
      have hu : IsUnit (-1 : Matrix (Fin m) (Fin m) K) :=
        (Matrix.isUnit_iff_isUnit_det _).2 (by rw [hdet]; exact isUnit_one.neg)
      refine ⟨hu.unit, ?_, ?_⟩
      · show (-1 : Matrix (Fin m) (Fin m) K) * D = D * (-1)
        simp
      · ext; simp [Matrix.GeneralLinearGroup.val_det_apply, hdet, h1]

end CFSG.LeanEval.Ore.F3
