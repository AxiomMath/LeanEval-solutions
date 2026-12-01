module

public import LeanEval.Ore.Lie.GLCore.Defs
public import LeanEval.Ore.Lie.PSL.CyclicFactor
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly

/-!
# Certificates for `CycFact` / `IsCyc` (cyclic vector criterion)

`isCyc_of_krylov`: if `f(B) = 0`, `f` monic of degree `n`, and the Krylov matrix of some vector is
invertible, then `B` is cyclic with characteristic polynomial `f`.
`cycFact_of_certO`: explicit certificate `A = B * E`.
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Matrix Polynomial CFSG.LeanEval.Ore

variable {K : Type*} [Field K]

theorem aeval_mulVec_krylov {n : ℕ} (B : Matrix (Fin n) (Fin n) K) (v : Fin n → K) (p : K[X])
    (hp : p.natDegree < n) :
    aeval B p *ᵥ v = krylovMat B v *ᵥ (fun k : Fin n => p.coeff k) := by
  rw [aeval_eq_sum_range' hp, Matrix.sum_mulVec]
  ext i
  simp only [krylovMat, Matrix.mulVec, dotProduct, Finset.sum_apply, Matrix.smul_mulVec, Pi.smul_apply,
    smul_eq_mul, Matrix.of_apply]
  refine Eq.trans (Fin.sum_univ_eq_sum_range (fun k => p.coeff k * ∑ x_1,
      (B ^ k : Matrix (Fin n) (Fin n) K) i x_1 * v x_1) n).symm ?_
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem isCyc_of_krylov {n : ℕ} {B : Matrix (Fin n) (Fin n) K} {f : K[X]} (hf : f.Monic)
    (hd : f.natDegree = n) (h0 : aeval B f = 0) (v : Fin n → K) (Ki : Matrix (Fin n) (Fin n) K)
    (hK : krylovMat B v * Ki = 1) : IsCyc B f := by
  have hK' : Ki * krylovMat B v = 1 := mul_eq_one_comm.1 hK
  set m := minpoly K B with hm
  have hmf : m ∣ f := minpoly.dvd K B h0
  have hmon : m.Monic := minpoly.monic (IsIntegral.of_finite K B)
  have hnd : n ≤ m.natDegree := by
    by_contra hlt
    simp only [not_le] at hlt
    have h1 := aeval_mulVec_krylov B v m hlt
    rw [minpoly.aeval K B, Matrix.zero_mulVec] at h1
    have h2 : (fun k : Fin n => m.coeff k) = 0 := by
      have := congrArg (fun x => Ki *ᵥ x) h1.symm
      simp only [Matrix.mulVec_mulVec, hK', Matrix.one_mulVec, Matrix.mulVec_zero] at this
      exact this
    have h3 := congrArg (fun g => g ⟨m.natDegree, hlt⟩) h2
    simp only [Pi.zero_apply] at h3
    have : m.coeff m.natDegree = 1 := hmon
    rw [this] at h3
    exact one_ne_zero h3
  have hmeq : m = f := (Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmon hf hmf (by omega)).symm
  refine ⟨?_, hmeq⟩
  have hcp : B.charpoly.natDegree = n := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hdvd : m ∣ B.charpoly := Matrix.minpoly_dvd_charpoly B
  have := Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmon (Matrix.charpoly_monic B) hdvd
    (by omega)
  exact this.trans hmeq

theorem cycFact_of_certO {n : ℕ} {f : K[X]} (hf : f.Monic) (hd : f.natDegree = n)
    (A B Bi Ai : Matrix (Fin n) (Fin n) K) (hAA : A * Ai = 1) (hBB : B * Bi = 1)
    (hB0 : aeval B f = 0) (hE0 : aeval (Ai * B) f = 0) (v w : Fin n → K)
    (K1 K2 : Matrix (Fin n) (Fin n) K) (h1 : krylovMat B v * K1 = 1)
    (h2 : krylovMat (Ai * B) w * K2 = 1) : CycFact f A := by
  have hAA' : Ai * A = 1 := mul_eq_one_comm.1 hAA
  have hBB' : Bi * B = 1 := mul_eq_one_comm.1 hBB
  have hEE : (Bi * A) * (Ai * B) = 1 := by
    calc (Bi * A) * (Ai * B) = Bi * (A * Ai) * B := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hAA, Matrix.mul_one, hBB']
  have hdet : IsUnit (Bi * A).det := by
    have := congrArg Matrix.det hEE
    rw [det_mul, det_one] at this
    exact IsUnit.of_mul_eq_one _ this
  have hinv : (Bi * A)⁻¹ = Ai * B := Matrix.inv_eq_right_inv hEE
  refine ⟨B, Bi * A, hdet, ?_, isCyc_of_krylov hf hd hB0 v K1 h1, ?_⟩
  · rw [← Matrix.mul_assoc, hBB, Matrix.one_mul]
  · rw [hinv]; exact isCyc_of_krylov hf hd hE0 w K2 h2


theorem vecMulVec_mulVec' {n : ℕ} (u s v : Fin n → K) :
    vecMulVec u s *ᵥ v = (s ⬝ᵥ v) • u := by
  ext i
  simp [Matrix.mulVec, vecMulVec, dotProduct, Finset.mul_sum, Finset.sum_mul, mul_comm, mul_left_comm]

theorem phiFact_of_cert {n : ℕ} {φ f : K[X]} (hf : f.Monic) (hd : f.natDegree = n)
    (A B Bi Ai : Matrix (Fin n) (Fin n) K) (hAA : A * Ai = 1) (hBB : B * Bi = 1)
    (hB0 : aeval B f = 0) (hE0 : aeval (Ai * B) f = 0) (v w : Fin n → K)
    (K1 K2 : Matrix (Fin n) (Fin n) K) (h1 : krylovMat B v * K1 = 1)
    (h2 : krylovMat (Ai * B) w * K2 = 1) (c0 r0 u s p1 p2 : Fin n → K)
    (hφB : aeval B φ = vecMulVec u s) (hk1 : aeval (Ai * B) φ *ᵥ p1 = 0)
    (hk2 : aeval (Ai * B) φ *ᵥ p2 = 0) (hc0 : ∀ k : K, c0 ≠ k • u)
    (hr0 : r0 ⬝ᵥ p1 ≠ 0 ∨ r0 ⬝ᵥ p2 ≠ 0) : PhiFact φ f A c0 r0 := by
  have hAA' : Ai * A = 1 := mul_eq_one_comm.1 hAA
  have hBB' : Bi * B = 1 := mul_eq_one_comm.1 hBB
  have hEE : (Bi * A) * (Ai * B) = 1 := by
    calc (Bi * A) * (Ai * B) = Bi * (A * Ai) * B := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hAA, Matrix.mul_one, hBB']
  have hdet : IsUnit (Bi * A).det := by
    have := congrArg Matrix.det hEE
    rw [det_mul, det_one] at this
    exact IsUnit.of_mul_eq_one _ this
  have hinv : (Bi * A)⁻¹ = Ai * B := Matrix.inv_eq_right_inv hEE
  refine ⟨B, Bi * A, hdet, ?_, isCyc_of_krylov hf hd hB0 v K1 h1, ?_, ?_, ?_⟩
  · rw [← Matrix.mul_assoc, hBB, Matrix.one_mul]
  · rw [hinv]; exact isCyc_of_krylov hf hd hE0 w K2 h2
  · intro x hx
    rw [hφB, vecMulVec_mulVec'] at hx
    exact hc0 _ hx.symm
  · rw [hinv]
    rcases hr0 with h | h
    · exact ⟨p1, hk1, h⟩
    · exact ⟨p2, hk2, h⟩

end CFSG.LeanEval.Ore.GLCore
