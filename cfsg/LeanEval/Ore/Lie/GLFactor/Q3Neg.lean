module

public import LeanEval.Ore.Lie.GLFactor.Q3Comp
public import LeanEval.Ore.Lie.GLFactor.Q3Cop
public import LeanEval.Ore.Lie.GLFactor.CoprimeWeak

/-!
# `q = 3`: `P = -I_{n-1} ⊕ 1` (`n` odd) is `s · (g₀ s g₀⁻¹)⁻¹` with `s` weakly regular
-/

public section

namespace CFSG.LeanEval.Ore

open Matrix Polynomial

variable {K : Type} [Field K]

/-- signs conjugating `P·cN` to `cN` -/
@[expose] def epsN (K : Type) [Field K] (m : ℕ) : Fin (2*m+3) → K :=
  fun i => if (i : ℕ) = 2*m+2 then -1 else (-1) ^ (i : ℕ)

/-- `P = -I_{n-1} ⊕ 1` -/
@[expose] def pN (K : Type) [Field K] (m : ℕ) : Fin (2*m+3) → K :=
  fun i => if (i : ℕ) = 2*m+2 then 1 else -1

theorem neg_one_pow_mul_self (j : ℕ) : ((-1 : K) ^ j) * (-1) ^ j = 1 := by
  rw [← mul_pow]; simp

theorem epsN_mul_epsN (m : ℕ) (i : Fin (2*m+3)) : epsN K m i * epsN K m i = 1 := by
  unfold epsN
  split_ifs
  · simp
  · exact neg_one_pow_mul_self _

theorem pN_cN (m : ℕ) :
    Matrix.diagonal (pN K m) * cN K m =
      Matrix.diagonal (epsN K m) * cN K m * Matrix.diagonal (epsN K m) := by
  ext i j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [cN, Matrix.of_apply]
  by_cases hj : (j : ℕ) = 2*m+2
  · simp only [hj, if_true]
    by_cases hi0 : (i : ℕ) = 0
    · simp [hi0, pN, epsN, hj]
    · by_cases hil : (i : ℕ) = 2*m+2
      · simp [hil, hi0, pN, epsN, hj]
      · simp [hi0, hil]
  · simp only [hj, if_false]
    by_cases hij : (i : ℕ) = j + 1
    · simp only [hij, if_true, mul_one]
      by_cases hil : (i : ℕ) = 2*m+2
      · have hj1 : (j : ℕ) = 2*m+1 := by omega
        have e_i : epsN K m i = -1 := by simp [epsN, hil]
        have p_i : pN K m i = 1 := by simp [pN, hil]
        have e_j : epsN K m j = -1 := by
          simp only [epsN, hj, if_false, hj1]
          rw [pow_succ, pow_mul]; simp
        rw [e_i, p_i, e_j]; ring
      · have e_i : epsN K m i = (-1) ^ ((j : ℕ) + 1) := by simp only [epsN]; rw [if_neg hil, hij]
        have p_i : pN K m i = -1 := by simp [pN, hil]
        have e_j : epsN K m j = (-1) ^ (j : ℕ) := by simp [epsN, hj]
        rw [e_i, p_i, e_j, pow_succ]
        have := neg_one_pow_mul_self (K := K) j
        linear_combination this
    · simp [hij]

theorem neg_one_pow_N (m : ℕ) : (-1 : K) ^ (2*m+3) = -1 := Odd.neg_one_pow ⟨m+1, by ring⟩

theorem cN_det (m : ℕ) : (cN K m).det = 1 := by
  rw [Matrix.det_eq_sign_charpoly_coeff, cN_charpoly, Fintype.card_fin]
  have h1 : ((X : K[X]) ^ (2*m+3) + X ^ (2*m+2) - 1).coeff 0 = -1 := by
    simp [coeff_sub, coeff_add, coeff_X_pow, coeff_one]
  rw [h1]
  rw [neg_one_pow_N m]; ring

theorem q3_neg_core (h3 : (3 : K) = 0) (m : ℕ) :
    ∃ s g₀ : GL (Fin (2*m+3)) K, WeakReg (s : Matrix (Fin (2*m+3)) (Fin (2*m+3)) K) ∧
      WeakReg ((g₀ * s * g₀⁻¹ : GL (Fin (2*m+3)) K) : Matrix (Fin (2*m+3)) (Fin (2*m+3)) K) ∧
      IsSquare ((s : Matrix (Fin (2*m+3)) (Fin (2*m+3)) K).det) ∧
      IsSquare ((g₀ : Matrix (Fin (2*m+3)) (Fin (2*m+3)) K).det) ∧
      ((s * (g₀ * s * g₀⁻¹)⁻¹ : GL (Fin (2*m+3)) K) : Matrix (Fin (2*m+3)) (Fin (2*m+3)) K) =
        Matrix.diagonal (pN K m) := by
  classical
  have hU : IsUnit (cN K m) := (Matrix.isUnit_iff_isUnit_det _).2 (by rw [cN_det]; exact isUnit_one)
  set s' : GL (Fin (2*m+3)) K := hU.unit with hs'
  have hs'v : (s' : Matrix (Fin (2*m+3)) (Fin (2*m+3)) K) = cN K m := rfl
  have hDD : Matrix.diagonal (epsN K m) * Matrix.diagonal (epsN K m) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [epsN_mul_epsN]
    · simp [hij]
  set DG : GL (Fin (2*m+3)) K := ⟨Matrix.diagonal (epsN K m), Matrix.diagonal (epsN K m), hDD, hDD⟩ with hDG
  have hDGv : (DG : Matrix (Fin (2*m+3)) (Fin (2*m+3)) K) = Matrix.diagonal (epsN K m) := rfl
  have hDGi : ((DG⁻¹ : GL (Fin (2*m+3)) K) : Matrix (Fin (2*m+3)) (Fin (2*m+3)) K) =
      Matrix.diagonal (epsN K m) := rfl
  set s : GL (Fin (2*m+3)) K := DG * s' * DG⁻¹ with hs
  have hsv : (s : Matrix (Fin (2*m+3)) (Fin (2*m+3)) K) = Matrix.diagonal (pN K m) * cN K m := by
    rw [hs, Units.val_mul, Units.val_mul, hDGv, hDGi, hs'v, pN_cN]
  have hcs : (s : Matrix (Fin (2*m+3)) (Fin (2*m+3)) K).charpoly = X ^ (2*m+3) + X ^ (2*m+2) - 1 := by
    rw [hs, Units.val_mul, Units.val_mul, Matrix.coe_units_inv, Matrix.charpoly_units_conj, hs'v, cN_charpoly]
  have hcop := coprime_fN h3 m
  have hW : WeakReg (s : Matrix (Fin (2*m+3)) (Fin (2*m+3)) K) :=
    weak_of_coprime_reverse _ (Matrix.isUnits_det_units s) (by rw [hcs]; exact hcop)
  have hW' : WeakReg (s' : Matrix (Fin (2*m+3)) (Fin (2*m+3)) K) :=
    weak_of_coprime_reverse _ (Matrix.isUnits_det_units s') (by rw [hs'v, cN_charpoly]; exact hcop)
  -- the conjugator
  obtain ⟨g₀, hg, hgd⟩ : ∃ g₀ : GL (Fin (2*m+3)) K, g₀ * s * g₀⁻¹ = s' ∧
      (g₀ : Matrix (Fin (2*m+3)) (Fin (2*m+3)) K).det = 1 := by
    have hδ : (Matrix.diagonal (epsN K m)).det * (Matrix.diagonal (epsN K m)).det = 1 := by
      rw [← Matrix.det_mul, hDD, Matrix.det_one]
    rcases mul_self_eq_one_iff.1 hδ with hδ1 | hδ1
    · refine ⟨DG⁻¹, ?_, by rw [hDGi, hδ1]⟩
      rw [hs]; group
    · have hnU : IsUnit (-(cN K m)) := (Matrix.isUnit_iff_isUnit_det _).2 (by
        rw [Matrix.det_neg, cN_det, Fintype.card_fin]
        have : (-1 : K) ^ (2*m+3) = -1 := neg_one_pow_N m
        rw [this]; simp)
      set tG : GL (Fin (2*m+3)) K := hnU.unit with htG
      have htGv : (tG : Matrix (Fin (2*m+3)) (Fin (2*m+3)) K) = -(cN K m) := rfl
      have hcomm : tG * s' = s' * tG := by
        apply Units.ext
        rw [Units.val_mul, Units.val_mul, htGv, hs'v]
        simp
      refine ⟨tG * DG⁻¹, ?_, ?_⟩
      · calc tG * DG⁻¹ * s * (tG * DG⁻¹)⁻¹ = tG * (DG⁻¹ * s * DG) * tG⁻¹ := by group
          _ = tG * s' * tG⁻¹ := by rw [hs]; group
          _ = s' := by rw [hcomm]; group
      · rw [Units.val_mul, Matrix.det_mul, htGv, hDGi, hδ1, Matrix.det_neg, cN_det, Fintype.card_fin]
        have : (-1 : K) ^ (2*m+3) = -1 := neg_one_pow_N m
        rw [this]; simp
  have hdets : (s : Matrix (Fin (2*m+3)) (Fin (2*m+3)) K).det = 1 := by
    rw [hs, Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, hs'v, cN_det]
    have hδ : (Matrix.diagonal (epsN K m)).det * (Matrix.diagonal (epsN K m)).det = 1 := by
      rw [← Matrix.det_mul, hDD, Matrix.det_one]
    rw [hDGv, hDGi]; simpa using hδ
  refine ⟨s, g₀, hW, by rw [hg]; exact hW', by rw [hdets]; exact ⟨1, by simp⟩, by rw [hgd]; exact ⟨1, by simp⟩, ?_⟩
  rw [hg, Units.val_mul, Matrix.coe_units_inv, hsv, hs'v]
  rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hU), Matrix.mul_one]

end CFSG.LeanEval.Ore
