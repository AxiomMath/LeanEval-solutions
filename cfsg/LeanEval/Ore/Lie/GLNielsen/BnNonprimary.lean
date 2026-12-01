module

public import LeanEval.Ore.Lie.GLNielsen.Lemma7
public import LeanEval.Ore.Lie.GLNielsen.Decomp
public import LeanEval.Ore.Lie.PSU.Small2.Defs

/-!
# N1 `bn_nonprimary` from `lemma7`, `nonPrimary_conj_blockDiag`, `blockTri_conj_blockDiag`
-/

public section

namespace CFSG.LeanEval.Ore.GLNielsen

open Polynomial Matrix CFSG.LeanEval.Ore.GLCore CFSG.LeanEval.Ore.SUn.Small2

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem bn_nonprimary {f g : K[X]} (hf : f.Monic) (hg : g.Monic)
    (hfd : f.natDegree = Fintype.card ι) (hgd : g.natDegree = Fintype.card ι)
    (hf0 : f.coeff 0 ≠ 0) (hg0 : g.coeff 0 ≠ 0) {M : Matrix ι ι K} (hM : NonPrimary M)
    (hdet : M.det = f.coeff 0 * g.coeff 0) :
    ∃ B E : Matrix ι ι K, M = B * E ∧ IsCyc B f ∧ IsCyc E g := by
  obtain ⟨p₀, r₀, hcop₀, hp₀, hr₀, hch₀⟩ := hM
  have hmon : (p₀ * r₀).Monic := hch₀ ▸ Matrix.charpoly_monic M
  have hp0ne : p₀ ≠ 0 := by rintro rfl; simp at hp₀
  have hr0ne : r₀ ≠ 0 := by rintro rfl; simp at hr₀
  have hlc : p₀.leadingCoeff * r₀.leadingCoeff = 1 := by
    rw [← leadingCoeff_mul]; exact hmon
  have hlcp : p₀.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hp0ne
  set a := p₀.leadingCoeff with ha
  set p := C a⁻¹ * p₀ with hpdef
  set r := C a * r₀ with hrdef
  have hpm : p.Monic := by
    rw [hpdef, Monic, leadingCoeff_mul, leadingCoeff_C]
    exact inv_mul_cancel₀ hlcp
  have hpr : p * r = M.charpoly := by
    rw [hpdef, hrdef, hch₀]
    calc C a⁻¹ * p₀ * (C a * r₀) = (C a⁻¹ * C a) * (p₀ * r₀) := by ring
      _ = p₀ * r₀ := by rw [← C_mul, inv_mul_cancel₀ hlcp, C_1, one_mul]
  have hcop : IsCoprime p r :=
    (isCoprime_mul_unit_left_left (isUnit_C.2 (inv_ne_zero hlcp).isUnit) _ _).2
      ((isCoprime_mul_unit_left_right (isUnit_C.2 hlcp.isUnit) _ _).2 hcop₀)
  have hpd : p.natDegree = p₀.natDegree := natDegree_C_mul (inv_ne_zero hlcp)
  have hrd : r.natDegree = r₀.natDegree := natDegree_C_mul hlcp
  have hp0 : 0 < p.natDegree := hpd ▸ hp₀
  have hr0 : 0 < r.natDegree := hrd ▸ hr₀
  obtain ⟨e, P, Pi, M₁, M₂, hP, hPi, hMeq, hM₁, hM₂⟩ :=
    nonPrimary_conj_blockDiag hcop hpm hp0 hr0 hpr.symm
  have hp0ne' : p ≠ 0 := hpm.ne_zero
  have hr0ne' : r ≠ 0 := by intro h; rw [h] at hr0; simp at hr0
  have hcard : p.natDegree + r.natDegree = Fintype.card ι := by
    rw [← natDegree_mul hp0ne' hr0ne', hpr, Matrix.charpoly_natDegree_eq_dim]
  set X := Matrix.fromBlocks M₁ 0 0 M₂ with hX
  have hdetX : M₁.det * M₂.det = f.coeff 0 * g.coeff 0 := by
    rw [← hdet, hMeq, det_conj_eq _ _ _ hP, Matrix.reindex_apply, Matrix.det_submatrix_equiv_self,
      hX, Matrix.det_fromBlocks_zero₂₁]
  have hfg : M₁.det * M₂.det ≠ 0 := by rw [hdetX]; exact mul_ne_zero hf0 hg0
  have hu1 : IsUnit M₁.det := (left_ne_zero_of_mul hfg).isUnit
  have hu2 : IsUnit M₂.det := (right_ne_zero_of_mul hfg).isUnit
  obtain ⟨C, B0, E0, hBE, hB0, hE0⟩ := lemma7 hp0 hr0 M₁ M₂ hu1 hu2 hf hg (hfd.trans hcard.symm)
    (hgd.trans hcard.symm) hdetX
  have hcop' : IsCoprime M₁.charpoly M₂.charpoly := by rw [hM₁, hM₂]; exact hcop
  obtain ⟨Q, Qi, hQ, hQi, hQeq⟩ := blockTri_conj_blockDiag M₁ M₂ C hcop'
  have hXeq : X = Qi * (B0 * E0) * Q := by
    rw [← hBE]
    calc X = (Qi * Q) * X * (Qi * Q) := by rw [hQi, Matrix.one_mul, Matrix.mul_one]
      _ = Qi * (Q * X * Qi) * Q := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [← hQeq]
  have hQ1 : (Qi * B0 * Q) * (Qi * E0 * Q) = X := by
    rw [hXeq]
    calc Qi * B0 * Q * (Qi * E0 * Q) = Qi * B0 * (Q * Qi) * E0 * Q := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hB1 := isCyc_conjM Qi Q hQi hQ hB0
  have hE1 := isCyc_conjM Qi Q hQi hQ hE0
  refine ⟨P * Matrix.reindex e e (Qi * B0 * Q) * Pi, P * Matrix.reindex e e (Qi * E0 * Q) * Pi, ?_,
    isCyc_conjM P Pi hP hPi (isCyc_reindex e hB1), isCyc_conjM P Pi hP hPi (isCyc_reindex e hE1)⟩
  have hre : Matrix.reindex e e X = Matrix.reindex e e (Qi * B0 * Q) *
      Matrix.reindex e e (Qi * E0 * Q) := by
    rw [← hQ1]
    simp only [Matrix.reindex_apply]
    exact (Matrix.submatrix_mul_equiv (Qi * B0 * Q) (Qi * E0 * Q) e.symm e.symm e.symm).symm
  rw [hMeq, hre]
  rw [show P * Matrix.reindex e e (Qi * B0 * Q) * Pi * (P * Matrix.reindex e e (Qi * E0 * Q) * Pi)
      = P * Matrix.reindex e e (Qi * B0 * Q) * (Pi * P) * Matrix.reindex e e (Qi * E0 * Q) * Pi by
      simp only [Matrix.mul_assoc], hPi, Matrix.mul_one]
  simp only [Matrix.mul_assoc]

end CFSG.LeanEval.Ore.GLNielsen
