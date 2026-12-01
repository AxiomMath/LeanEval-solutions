module

public import LeanEval.Ore.Lie.GLNielsen.Schur
public import LeanEval.Ore.Lie.GLNielsen.Stubs
public import LeanEval.Ore.Lie.GLNielsen.MrOne
public import LeanEval.Ore.Lie.GLNielsen.SchurTwo

/-!
# Nielsen N6: `nielsen_two`

Every nonscalar `M ∈ M_n(K)`, `n ≥ 4`, `|K| ≥ 4`, with `det M = f₀ g₀` is `B * E` with `B`, `E` cyclic of
characteristic polynomials `f = f₁ f₂`, `g = g₁ g₂` (`deg f₁ = deg g₁ = 2`, coprime pairs).
-/

public section

namespace CFSG.LeanEval.Ore.GLNielsen

open Polynomial Matrix CFSG.LeanEval.Ore.GLCore CFSG.LeanEval.Ore.SUn.Small2

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem isUnit_det_of_isCyc {m : Type*} [Fintype m] [DecidableEq m] {B : Matrix m m K} {f : K[X]}
    (h : IsCyc B f) (hf0 : f.coeff 0 ≠ 0) : IsUnit B.det := by
  rw [isUnit_iff_ne_zero, Matrix.det_eq_sign_charpoly_coeff, h.1]
  exact mul_ne_zero (by simp) hf0

theorem isCyc_reindex' {m : Type*} [Fintype m] [DecidableEq m] (e : m ≃ ι) {B : Matrix m m K}
    {f : K[X]} (h : IsCyc B f) : IsCyc (Matrix.reindex e e B) f := by
  refine ⟨by rw [Matrix.charpoly_reindex, h.1], ?_⟩
  have := minpoly.algEquiv_eq (Matrix.reindexAlgEquiv K K e) B
  rw [Matrix.reindexAlgEquiv_apply] at this
  rw [this, h.2]

theorem isCyc_conj_unit {B : Matrix ι ι K} {f : K[X]} (Q : Matrix ι ι K) (hQ : IsUnit Q.det)
    (h : IsCyc B f) : IsCyc (Q⁻¹ * B * Q) f :=
  isCyc_conjM Q⁻¹ Q (Matrix.nonsing_inv_mul _ hQ) (Matrix.mul_nonsing_inv _ hQ) h

theorem rank_eq_zero' {A : Matrix ι ι K} (h : A.rank = 0) : A = 0 := by
  rw [Matrix.rank] at h
  have := Submodule.finrank_eq_zero.1 h
  rw [LinearMap.range_eq_bot] at this
  exact Matrix.toLin'.injective (by rw [map_zero]; exact this)

theorem nielsen_two (hK : 4 ≤ Nat.card K) (hn : 4 ≤ Fintype.card ι)
    {f₁ f₂ g₁ g₂ : K[X]} (hf₁ : f₁.Monic) (hf₂ : f₂.Monic) (hg₁ : g₁.Monic) (hg₂ : g₂.Monic)
    (hfd : (f₁ * f₂).natDegree = Fintype.card ι) (hgd : (g₁ * g₂).natDegree = Fintype.card ι)
    (hd₁ : f₁.natDegree = 2) (hd₂ : g₁.natDegree = 2)
    (hcf : IsCoprime f₁ f₂) (hcg : IsCoprime g₁ g₂)
    (hf0 : (f₁ * f₂).coeff 0 ≠ 0) (hg0 : (g₁ * g₂).coeff 0 ≠ 0)
    {M : Matrix ι ι K} (hM : ∀ c : K, M ≠ c • 1) (hdet : M.det = (f₁ * f₂).coeff 0 * (g₁ * g₂).coeff 0) :
    ∃ B E : Matrix ι ι K, M = B * E ∧ IsCyc B (f₁ * f₂) ∧ IsCyc E (g₁ * g₂) := by
  have hfm : (f₁ * f₂).Monic := hf₁.mul hf₂
  have hgm : (g₁ * g₂).Monic := hg₁.mul hg₂
  by_cases hnp : NonPrimary M
  · exact bn_nonprimary hfm hgm hfd hgd hf0 hg0 hnp hdet
  have hd₁' : f₂.natDegree = Fintype.card ι - 2 := by
    rw [hf₁.natDegree_mul hf₂, hd₁] at hfd; omega
  have hd₂' : g₂.natDegree = Fintype.card ι - 2 := by
    rw [hg₁.natDegree_mul hg₂, hd₂] at hgd; omega
  by_cases h1 : ∃ c : K, (M - c • 1).rank = 1
  · obtain ⟨c, hc⟩ := h1
    exact mr_one hf₁ hf₂ hgm hfd hgd hcf (by omega) (by omega) hf0 hg0 hc hnp hdet
  have hr : ∀ c : K, 2 ≤ (M - c • 1).rank := by
    intro c
    have hne : (M - c • 1).rank ≠ 1 := fun h => h1 ⟨c, h⟩
    have hne0 : (M - c • 1).rank ≠ 0 := by
      intro h0
      exact hM c (sub_eq_zero.1 (rank_eq_zero' h0))
    omega
  simp only [Polynomial.mul_coeff_zero] at hf0 hg0 hdet
  have hf10 : f₁.coeff 0 ≠ 0 := left_ne_zero_of_mul hf0
  have hf20 : f₂.coeff 0 ≠ 0 := right_ne_zero_of_mul hf0
  have hg10 : g₁.coeff 0 ≠ 0 := left_ne_zero_of_mul hg0
  have hg20 : g₂.coeff 0 ≠ 0 := right_ne_zero_of_mul hg0
  have hMu : IsUnit M.det := by
    rw [isUnit_iff_ne_zero, hdet]; exact mul_ne_zero hf0 hg0
  obtain ⟨e, Q, P, Bm, C, D, hQ, hQM, hP, hPd, hS⟩ :=
    schur_two hK hn (δ := f₁.coeff 0 * g₁.coeff 0) (mul_ne_zero hf10 hg10) hMu hr
  obtain ⟨A₁, A₂, hPA, hA₁, hA₂⟩ := bn_nonprimary (ι := Fin 2) hf₁ hg₁
    (by simpa using hd₁) (by simpa using hd₂) hf10 hg10 hP hPd
  have hu₁ : IsUnit A₁.det := isUnit_det_of_isCyc hA₁ hf10
  have hu₂ : IsUnit A₂.det := isUnit_det_of_isCyc hA₂ hg10
  have hPu : IsUnit P.det := by rw [hPd]; exact (mul_ne_zero hf10 hg10).isUnit
  have hQu : IsUnit Q := (Matrix.isUnit_iff_isUnit_det Q).2 hQ
  have hdetS : (D - C * P⁻¹ * Bm).det = f₂.coeff 0 * g₂.coeff 0 := by
    haveI : Invertible P := Matrix.invertibleOfIsUnitDet P hPu
    have h2 := congrArg Matrix.det hQM
    rw [Matrix.det_conj hQu, Matrix.det_reindex_self, Matrix.det_fromBlocks₁₁,
      Matrix.invOf_eq_nonsing_inv, hPd, hdet] at h2
    have hne : f₁.coeff 0 * g₁.coeff 0 ≠ 0 := mul_ne_zero hf10 hg10
    refine mul_left_cancel₀ hne ?_
    rw [← h2]; ring
  have hSd : Fintype.card (Fin (Fintype.card ι - 2)) = f₂.natDegree := by simp [hd₁']
  have hSd' : Fintype.card (Fin (Fintype.card ι - 2)) = g₂.natDegree := by simp [hd₂']
  obtain ⟨S₁, S₂, hSS, hS₁, hS₂⟩ := bn_nonprimary hf₂ hg₂ hSd.symm hSd'.symm hf20 hg20 hS hdetS
  have hfac := schur_factor A₁ A₂ Bm C D S₁ S₂ hu₁ hu₂ (by rw [← hPA, ← hSS])
  rw [← hPA] at hfac
  have hL : IsCyc (fromBlocks A₁ 0 (C * A₂⁻¹) S₁) (f₁ * f₂) :=
    minpoly_blockTri_lower hcf A₁ S₁ _ hA₁ hS₁
  have hU : IsCyc (fromBlocks A₂ (A₁⁻¹ * Bm) 0 S₂) (g₁ * g₂) :=
    minpoly_blockTri_upper hcg A₂ S₂ _ hA₂ hS₂
  have hMeq : M = Q⁻¹ * (Matrix.reindex e e (fromBlocks A₁ 0 (C * A₂⁻¹) S₁) *
      Matrix.reindex e e (fromBlocks A₂ (A₁⁻¹ * Bm) 0 S₂)) * Q := by
    have h3 : Matrix.reindex e e (fromBlocks P Bm C D) =
        Matrix.reindex e e (fromBlocks A₁ 0 (C * A₂⁻¹) S₁) *
          Matrix.reindex e e (fromBlocks A₂ (A₁⁻¹ * Bm) 0 S₂) := by
      rw [hfac]
      exact (Matrix.reindexAlgEquiv K K e).map_mul _ _
    have e1 : Q⁻¹ * Q = 1 := Matrix.nonsing_inv_mul _ hQ
    rw [← h3, ← hQM, show Q⁻¹ * (Q * M * Q⁻¹) * Q = (Q⁻¹ * Q) * M * (Q⁻¹ * Q) by
      simp only [Matrix.mul_assoc], e1, Matrix.one_mul, Matrix.mul_one]
  have e2 : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv _ hQ
  refine ⟨Q⁻¹ * Matrix.reindex e e (fromBlocks A₁ 0 (C * A₂⁻¹) S₁) * Q,
    Q⁻¹ * Matrix.reindex e e (fromBlocks A₂ (A₁⁻¹ * Bm) 0 S₂) * Q, ?_,
    isCyc_conj_unit Q hQ (isCyc_reindex' e hL), isCyc_conj_unit Q hQ (isCyc_reindex' e hU)⟩
  generalize Matrix.reindex e e (fromBlocks A₁ 0 (C * A₂⁻¹) S₁) = R1 at hMeq ⊢
  generalize Matrix.reindex e e (fromBlocks A₂ (A₁⁻¹ * Bm) 0 S₂) = R2 at hMeq ⊢
  rw [hMeq]
  calc Q⁻¹ * (R1 * R2) * Q = Q⁻¹ * R1 * (Q * Q⁻¹) * R2 * Q := by
        rw [e2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

end CFSG.LeanEval.Ore.GLNielsen
