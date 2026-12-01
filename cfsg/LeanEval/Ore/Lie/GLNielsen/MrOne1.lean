module

public import LeanEval.Ore.Lie.GLCore.Identity

/-!
# N5 `mr_one`, part 1: cyclicity of `c • B⁻¹`
-/

public section

namespace CFSG.LeanEval.Ore.GLNielsen

open Polynomial Matrix CFSG.LeanEval.Ore.GLCore

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem inv_smul_inv {B : Matrix ι ι K} (hu : IsUnit B.det) {c : K} (hc : c ≠ 0) :
    (c • B⁻¹)⁻¹ = c⁻¹ • B := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.nonsing_inv_mul _ hu, mul_inv_cancel₀ hc, one_smul]

theorem isUnit_det_of_isCyc' {m : Type*} [Fintype m] [DecidableEq m] {B : Matrix m m K} {f : K[X]}
    (h : IsCyc B f) (hf0 : f.coeff 0 ≠ 0) : IsUnit B.det := by
  rw [isUnit_iff_ne_zero, Matrix.det_eq_sign_charpoly_coeff, h.1]
  exact mul_ne_zero (by simp) hf0

theorem exists_aeval_inv_gen (M : Matrix ι ι K) (h : IsUnit M.det) :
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

/-- a matrix with a spanning Krylov vector is cyclic -/
theorem isCyc_of_span [Nonempty ι] (B : Matrix ι ι K) (x : ι → K) (hx : ∀ y : ι → K, ∃ P : K[X], aeval B P *ᵥ x = y) :
    IsCyc B B.charpoly := by
  refine ⟨rfl, ?_⟩
  set m := minpoly K B with hm
  have hmon : m.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral B)
  have hdvd : m ∣ B.charpoly := Matrix.minpoly_dvd_charpoly B
  have hspan : ∀ y : ι → K, y ∈ Submodule.span K (Set.range fun k : Fin m.natDegree => B ^ (k : ℕ) *ᵥ x) := by
    intro y
    obtain ⟨P, hP⟩ := hx y
    set r := P %ₘ m with hr
    have hPr : aeval B P = aeval B r := by
      have := modByMonic_add_div P m
      conv_lhs => rw [← this]
      rw [map_add, map_mul, minpoly.aeval, zero_mul, add_zero]
    have hrd : r.natDegree < m.natDegree := by
      have hne : m ≠ 1 := by
        intro h1
        have := minpoly.ne_one K B
        exact this h1
      exact natDegree_modByMonic_lt P hmon hne
    rw [← hP, hPr, aeval_eq_sum_range' hrd, Matrix.sum_mulVec]
    refine Submodule.sum_mem _ fun k hk => ?_
    rw [Matrix.smul_mulVec]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨k, Finset.mem_range.1 hk⟩, rfl⟩)
  have hle : Fintype.card ι ≤ m.natDegree := by
    have h1 := finrank_range_le_card (R := K) (fun k : Fin m.natDegree => B ^ (k : ℕ) *ᵥ x)
    have h2 : Module.finrank K (Submodule.span K (Set.range fun k : Fin m.natDegree => B ^ (k : ℕ) *ᵥ x))
        = Fintype.card ι := by
      have : Submodule.span K (Set.range fun k : Fin m.natDegree => B ^ (k : ℕ) *ᵥ x) = ⊤ :=
        eq_top_iff.2 fun y _ => hspan y
      rw [this, finrank_top, Module.finrank_fintype_fun_eq_card]
    unfold Set.finrank at h1
    rw [h2] at h1
    simpa using h1
  have hdeg : B.charpoly.natDegree ≤ m.natDegree := by
    rw [Matrix.charpoly_natDegree_eq_dim]; exact hle
  first
    | exact eq_of_monic_of_dvd_of_natDegree_le hmon B.charpoly_monic hdvd hdeg
    | exact eq_of_monic_of_dvd_of_natDegree_le B.charpoly_monic hmon hdvd hdeg
    | exact (eq_of_monic_of_dvd_of_natDegree_le B.charpoly_monic hmon hdvd hdeg).symm
    | exact (eq_of_monic_of_dvd_of_natDegree_le hmon B.charpoly_monic hdvd hdeg).symm

/-- `c • B⁻¹` is cyclic when `B` is -/
theorem isCyc_smul_inv [Nonempty ι] {B : Matrix ι ι K} {f : K[X]} (hB : IsCyc B f) (hu : IsUnit B.det) {c : K}
    (hc : c ≠ 0) : IsCyc (c • B⁻¹) (c • B⁻¹).charpoly := by
  obtain ⟨x, -, hs⟩ := hB.exists_vec
  refine isCyc_of_span _ x fun y => ?_
  obtain ⟨r, hr⟩ := exists_aeval_inv_gen B hu
  obtain ⟨P, hP⟩ := hs y
  -- B = c • (c • B⁻¹)⁻¹, hence a polynomial in `c • B⁻¹`
  have hu' : IsUnit (c • B⁻¹).det := by
    rw [Matrix.det_smul, Matrix.det_nonsing_inv]
    exact (hc.isUnit.pow _).mul (by simpa using hu.unit⁻¹.isUnit)
  obtain ⟨s, hs'⟩ := exists_aeval_inv_gen (c • B⁻¹) hu'
  have hBs : aeval (c • B⁻¹) (C c * s) = B := by
    rw [map_mul, aeval_C, hs', Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
      inv_smul_inv hu hc, smul_smul, mul_inv_cancel₀ hc, one_smul]
  -- every polynomial in B is a polynomial in c • B⁻¹
  refine ⟨P.comp (C c * s), ?_⟩
  rw [Polynomial.aeval_comp, hBs]; exact hP

end CFSG.LeanEval.Ore.GLNielsen
