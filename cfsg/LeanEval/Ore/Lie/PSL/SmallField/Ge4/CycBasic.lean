module

public import LeanEval.Ore.Lie.PSL.CyclicFactor

public section

namespace CFSG.LeanEval.Ore

open Matrix Polynomial

variable {K : Type*} [Field K]

theorem aeval_conj_unit {m : ℕ} (P : (Matrix (Fin m) (Fin m) K)ˣ) (M : Matrix (Fin m) (Fin m) K)
    (p : K[X]) :
    aeval ((P : Matrix (Fin m) (Fin m) K) * M * (↑P⁻¹ : Matrix (Fin m) (Fin m) K)) p =
      (P : Matrix (Fin m) (Fin m) K) * aeval M p * (↑P⁻¹ : Matrix (Fin m) (Fin m) K) := by
  have hpow : ∀ k : ℕ, ((P : Matrix (Fin m) (Fin m) K) * M * (↑P⁻¹ : Matrix (Fin m) (Fin m) K)) ^ k =
      (P : Matrix (Fin m) (Fin m) K) * M ^ k * (↑P⁻¹ : Matrix (Fin m) (Fin m) K) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      calc _ = (P : Matrix (Fin m) (Fin m) K) * M ^ k * ((↑P⁻¹ : Matrix (Fin m) (Fin m) K) * (P : Matrix (Fin m) (Fin m) K)) * M * (↑P⁻¹ : Matrix (Fin m) (Fin m) K) := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [Units.inv_mul]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, Matrix.mul_add, Matrix.add_mul]
  | monomial k a =>
    simp only [aeval_monomial, hpow, Algebra.algebraMap_eq_smul_one]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul]

theorem isCyclicVec_conj {m : ℕ} (P : (Matrix (Fin m) (Fin m) K)ˣ) {M : Matrix (Fin m) (Fin m) K}
    {v : Fin m → K} (h : IsCyclicVec M v) :
    IsCyclicVec ((P : Matrix (Fin m) (Fin m) K) * M * (↑P⁻¹ : Matrix (Fin m) (Fin m) K))
      ((P : Matrix (Fin m) (Fin m) K) *ᵥ v) := by
  intro x
  obtain ⟨p, hp⟩ := h ((↑P⁻¹ : Matrix (Fin m) (Fin m) K) *ᵥ x)
  refine ⟨p, ?_⟩
  have e : (↑P⁻¹ : Matrix (Fin m) (Fin m) K) *ᵥ ((P : Matrix (Fin m) (Fin m) K) *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
  rw [aeval_conj_unit, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e, hp, Matrix.mulVec_mulVec,
    Units.mul_inv, Matrix.one_mulVec]

theorem isCyclicVec_of_isUnit_krylov {m : ℕ} {M : Matrix (Fin m) (Fin m) K} {v : Fin m → K}
    (h : IsUnit (krylovMat M v)) : IsCyclicVec M v := by
  intro x
  obtain ⟨c, hc⟩ := (Matrix.mulVec_surjective_iff_isUnit.2 h) x
  refine ⟨∑ k : Fin m, Polynomial.C (c k) * Polynomial.X ^ (k : ℕ), ?_⟩
  rw [← hc]
  have hp : aeval M (∑ k : Fin m, Polynomial.C (c k) * Polynomial.X ^ (k : ℕ)) =
      ∑ k : Fin m, c k • M ^ (k : ℕ) := by
    simp [map_sum, Algebra.smul_def]
  rw [hp, Matrix.sum_mulVec]
  ext i
  simp only [Matrix.smul_mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
    dotProduct, krylovMat, Matrix.of_apply]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem exists_aeval_inv {m : ℕ} (M : Matrix (Fin m) (Fin m) K) (h : IsUnit M.det) :
    ∃ r : K[X], aeval M r = M⁻¹ := by
  have hc0 : M.charpoly.coeff 0 ≠ 0 := by
    have := Matrix.det_eq_sign_charpoly_coeff M
    intro h0
    rw [h0, mul_zero] at this
    exact h.ne_zero this
  obtain ⟨q, hq⟩ := Polynomial.X_dvd_sub_C (p := M.charpoly)
  have h0 := Matrix.aeval_self_charpoly M
  have e : M.charpoly = X * q + C (M.charpoly.coeff 0) := by rw [← hq]; ring
  rw [e, map_add, map_mul, aeval_X, aeval_C] at h0
  refine ⟨-(C (M.charpoly.coeff 0)⁻¹ * q), ?_⟩
  symm
  apply Matrix.inv_eq_right_inv
  have : M * aeval M q = -(algebraMap K _ (M.charpoly.coeff 0)) := eq_neg_of_add_eq_zero_left h0
  rw [map_neg, map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_neg, Matrix.mul_smul, this, Algebra.algebraMap_eq_smul_one]
  simp [smul_smul, inv_mul_cancel₀ hc0]

theorem isCyclicVec_inv {m : ℕ} {M : Matrix (Fin m) (Fin m) K} {v : Fin m → K}
    (h : IsCyclicVec M v) (hd : IsUnit M.det) : IsCyclicVec M⁻¹ v := by
  have hd' : IsUnit (M⁻¹).det := by
    rw [Matrix.det_nonsing_inv]; exact (Ring.inverse_unit hd.unit ▸ (hd.unit⁻¹).isUnit : _)
  obtain ⟨r, hr⟩ := exists_aeval_inv (M⁻¹) hd'
  rw [Matrix.nonsing_inv_nonsing_inv _ hd] at hr
  intro x
  obtain ⟨p, hp⟩ := h x
  refine ⟨p.comp r, ?_⟩
  rw [← hp, Polynomial.aeval_comp, hr]

end CFSG.LeanEval.Ore
