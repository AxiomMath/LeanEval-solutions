module

public import LeanEval.Ore.Lie.GLNielsen.MrOne3
public import LeanEval.Ore.Lie.PSL.CyclicFactor

/-!
# N5 `mr_one`, part 4: the generic case `g ≠ charpoly (c B⁻¹)`

In the Krylov basis of `Y₀ = c B₀⁻¹` the companion matrices of `charpoly Y₀` and of `g` differ only in
the last column, so `E = Y₀ + α φᵀ` is cyclic of characteristic polynomial `g`; then `B₀ E = c + (B₀ α) φᵀ`.
-/

public section

namespace CFSG.LeanEval.Ore.GLNielsen

open Polynomial Matrix CFSG.LeanEval.Ore.GLCore CFSG.LeanEval.Ore

variable {K : Type*} [Field K]

/-- the last index -/
@[expose] def lastI {m : ℕ} (hm : 0 < m) : Fin m := ⟨m - 1, by omega⟩

theorem companion_sub {m : ℕ} (hm : 0 < m) (p q : K[X]) :
    (companionMat p : Matrix (Fin m) (Fin m) K) - companionMat q =
      vecMulVec (fun i : Fin m => q.coeff i - p.coeff i) (Pi.single (lastI hm) (1 : K)) := by
  ext i j
  have hj : ((j : ℕ) + 1 = m) ↔ j = lastI hm := by
    constructor
    · intro h; exact Fin.ext (by simp [lastI]; omega)
    · intro h; subst h; simp [lastI]; omega
  by_cases h : (j : ℕ) + 1 = m
  · have h' : j = lastI hm := hj.1 h
    subst h'
    simp [companionMat, vecMulVec_apply, h]; ring
  · have h' : j ≠ lastI hm := fun e => h (hj.2 e)
    simp [companionMat, vecMulVec_apply, h, h', Pi.single_apply]

theorem det_eq_coeff_zero {m : ℕ} {E : Matrix (Fin m) (Fin m) K} {g : K[X]} (h : IsCyc E g) :
    E.det = (-1) ^ m * g.coeff 0 := by
  rw [Matrix.det_eq_sign_charpoly_coeff, h.1]; simp

theorem generic_case {m : ℕ} (hm : 2 ≤ m) (B0 Y0 : Matrix (Fin m) (Fin m) K) {c : K} (hc : c ≠ 0)
    {f ŷ g : K[X]} (hB0 : IsCyc B0 f) (hY0 : IsCyc Y0 ŷ) (hBY : B0 * Y0 = c • 1)
    (hg : g.Monic) (hgd : g.natDegree = m) (hgy : g ≠ ŷ) (hco : g.coeff 0 = ŷ.coeff 0) :
    ∃ (E : Matrix (Fin m) (Fin m) K) (u φ : Fin m → K), u ≠ 0 ∧ φ ≠ 0 ∧ φ ⬝ᵥ u = 0 ∧
      IsCyc E g ∧ B0 * E = c • 1 + vecMulVec u φ := by
  classical
  have hm0 : 0 < m := by omega
  obtain ⟨x, -, hx⟩ := hY0.exists_vec
  have hcyY : IsCyclicVec Y0 x := hx
  have hYc : Y0.charpoly = ŷ := hY0.1
  have hK0 := isUnit_krylovMat Y0 x hcyY
  have e0 := mul_krylovMat Y0 x
  rw [hYc] at e0
  obtain ⟨Eg, hEg⟩ := exists_isCyc (ι := Fin m) hg (by simpa using hgd)
  obtain ⟨xg, -, hxg⟩ := hEg.exists_vec
  have hKg := isUnit_krylovMat Eg xg hxg
  have e1 := mul_krylovMat Eg xg
  rw [hEg.1] at e1
  set K0 := krylovMat Y0 x with hK0def
  set Kg := krylovMat Eg xg with hKgdef
  have hd0 : IsUnit K0.det := (Matrix.isUnit_iff_isUnit_det _).1 hK0
  have hdg : IsUnit Kg.det := (Matrix.isUnit_iff_isUnit_det _).1 hKg
  have a1 : K0 * K0⁻¹ = 1 := Matrix.mul_nonsing_inv _ hd0
  have a2 : K0⁻¹ * K0 = 1 := Matrix.nonsing_inv_mul _ hd0
  have b1 : Kg * Kg⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdg
  have b2 : Kg⁻¹ * Kg = 1 := Matrix.nonsing_inv_mul _ hdg
  set Cg : Matrix (Fin m) (Fin m) K := companionMat g with hCg
  set Cy : Matrix (Fin m) (Fin m) K := companionMat ŷ with hCy
  have hCgc : IsCyc Cg g := by
    have : Cg = Kg⁻¹ * Eg * Kg := by
      rw [Matrix.mul_assoc, e1, ← Matrix.mul_assoc, b2, Matrix.one_mul]
    rw [this]; exact isCyc_conjM Kg⁻¹ Kg b2 b1 hEg
  set E := K0 * Cg * K0⁻¹ with hE
  have hEc : IsCyc E g := isCyc_conjM K0 K0⁻¹ a1 a2 hCgc
  have hY0e : Y0 = K0 * Cy * K0⁻¹ := by
    calc Y0 = Y0 * K0 * K0⁻¹ := by rw [Matrix.mul_assoc, a1, Matrix.mul_one]
      _ = K0 * Cy * K0⁻¹ := by rw [e0]
  -- the rank-one difference
  set a : Fin m → K := fun i => ŷ.coeff i - g.coeff i with ha
  set e : Fin m → K := Pi.single (lastI hm0) 1 with he
  have hdiff : E = Y0 + vecMulVec (K0 *ᵥ a) (e ᵥ* K0⁻¹) := by
    have h1 : Cg - Cy = vecMulVec a e := companion_sub hm0 g ŷ
    have h2 : E - Y0 = K0 * (Cg - Cy) * K0⁻¹ := by
      rw [hE, hY0e, Matrix.mul_sub, Matrix.sub_mul]
    rw [h1, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul] at h2
    exact sub_eq_iff_eq_add'.1 h2
  set α : Fin m → K := K0 *ᵥ a with hα
  set φ : Fin m → K := e ᵥ* K0⁻¹ with hφ
  have ha0 : a ≠ 0 := by
    intro h0
    apply hgy
    have hyd : ŷ.natDegree = m := by simpa using hY0.natDegree_eq
    have hym : ŷ.Monic := hY0.monic
    refine Polynomial.ext fun k => ?_
    rcases lt_trichotomy k m with hk | hk | hk
    · have := congrFun h0 ⟨k, hk⟩
      simp only [ha, Pi.zero_apply, sub_eq_zero] at this
      exact this.symm
    · rw [hk, ← hgd, hg.coeff_natDegree, hgd, ← hyd, hym.coeff_natDegree]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]
  have hα0 : α ≠ 0 := by
    intro h0
    exact ha0 (Matrix.eq_zero_of_mulVec_eq_zero (by simpa using hd0.ne_zero) h0)
  have hφ0 : φ ≠ 0 := by
    intro h0
    have : e = 0 := by
      have h3 : φ ᵥ* K0 = e := by rw [hφ, Matrix.vecMul_vecMul, a2, Matrix.vecMul_one]
      rw [← h3, h0, Matrix.zero_vecMul]
    have := congrFun this (lastI hm0)
    simp [he] at this
  -- invertibility of B0, Y0
  have hcu : IsUnit c := hc.isUnit
  have hYB : Y0 * B0 = c • 1 := by
    have h1 : B0 * (c⁻¹ • Y0) = 1 := by
      rw [Matrix.mul_smul, hBY, smul_smul, inv_mul_cancel₀ hc, one_smul]
    have h2 := mul_eq_one_comm.1 h1
    rw [Matrix.smul_mul] at h2
    have := congrArg (fun M => c • M) h2
    simpa [smul_smul, mul_inv_cancel₀ hc] using this
  set u : Fin m → K := B0 *ᵥ α with hu
  have hYu : Y0 *ᵥ u = c • α := by
    rw [hu, Matrix.mulVec_mulVec, hYB, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hu0 : u ≠ 0 := by
    intro h0
    rw [h0, Matrix.mulVec_zero] at hYu
    exact hα0 ((smul_eq_zero.1 hYu.symm).resolve_left hc)
  have hBE : B0 * E = c • 1 + vecMulVec u φ := by
    rw [hdiff, Matrix.mul_add, hBY, Matrix.mul_vecMulVec]
  -- determinant
  have hdetY : Y0.det = (-1) ^ m * ŷ.coeff 0 := det_eq_coeff_zero hY0
  have hdetE : E.det = Y0.det := by rw [det_eq_coeff_zero hEc, hdetY, hco]
  have hdY0 : Y0.det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hBY
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_smul, Matrix.det_one, mul_one] at this
    exact pow_ne_zero _ hc this.symm
  set β : Fin m → K := c⁻¹ • u with hβ
  have hYβ : Y0 *ᵥ β = α := by
    rw [hβ, Matrix.mulVec_smul, hYu, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have hEfac : E = Y0 * (1 + vecMulVec β φ) := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_vecMulVec, hYβ]; exact hdiff
  have hdetβ : (1 + vecMulVec β φ).det = 1 + φ ⬝ᵥ β := by
    rw [vecMulVec_eq Unit]
    exact Matrix.det_one_add_replicateCol_mul_replicateRow β φ
  have hφβ : φ ⬝ᵥ β = 0 := by
    have h1 := hdetE
    rw [hEfac, Matrix.det_mul, hdetβ] at h1
    have : Y0.det * (1 + φ ⬝ᵥ β) = Y0.det * 1 := by rw [h1, mul_one]
    have := mul_left_cancel₀ hdY0 this
    linear_combination this
  refine ⟨E, u, φ, hu0, hφ0, ?_, hEc, hBE⟩
  have : φ ⬝ᵥ u = c * (φ ⬝ᵥ β) := by
    rw [hβ, dotProduct_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  rw [this, hφβ, mul_zero]

end CFSG.LeanEval.Ore.GLNielsen
