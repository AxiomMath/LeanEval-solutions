module

public import LeanEval.Ore.Lie.GLNielsen.InvFrev

/-!
# `2 × 2` helpers for `gl2_factor`: nonscalar matrices are cyclic; factorisation transfers along similarity
-/

public section

namespace CFSG.LeanEval.Ore.GLNielsen

open Matrix Polynomial CFSG.LeanEval.Ore.GLCore CFSG.LeanEval.Ore.SUn.Small2

variable {K : Type*} [Field K]

/-- a non-scalar `2 × 2` matrix is cyclic -/
theorem isCyc_charpoly_of_nonscalar (M : Matrix (Fin 2) (Fin 2) K) (h : ¬ ∃ c : K, M = c • 1) :
    IsCyc M M.charpoly := by
  refine ⟨rfl, ?_⟩
  have hm : (minpoly K M).Monic := minpoly.monic (Matrix.isIntegral M)
  have hdvd : minpoly K M ∣ M.charpoly := Matrix.minpoly_dvd_charpoly M
  have hcm := Matrix.charpoly_monic M
  have hcd : M.charpoly.natDegree = 2 := by
    rw [Matrix.charpoly_natDegree_eq_dim]; simp
  have hdeg : 2 ≤ (minpoly K M).natDegree := by
    by_contra hlt
    push Not at hlt
    have hle : (minpoly K M).natDegree ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hle with h0 | h1
    · have hc := Polynomial.eq_C_of_natDegree_eq_zero h0
      have hl : (minpoly K M).coeff 0 = 1 := by
        have := hm.coeff_natDegree; rwa [h0] at this
      have : minpoly K M = 1 := by rw [hc, hl, map_one]
      have h2 := minpoly.aeval K M
      rw [this] at h2
      simp at h2
    · have he := Polynomial.Monic.eq_X_add_C hm h1
      have h2 := minpoly.aeval K M
      rw [he] at h2
      apply h
      refine ⟨-(minpoly K M).coeff 0, ?_⟩
      simp only [map_add, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one] at h2
      rw [neg_smul, eq_neg_iff_add_eq_zero]
      exact h2
  have := Polynomial.eq_of_monic_of_dvd_of_natDegree_le hm hcm hdvd (by omega)
  exact this.symm

theorem factor_of_similar {ι : Type*} [Fintype ι] [DecidableEq ι] {M T B E : Matrix ι ι K}
    {h f g : K[X]} (hM : IsCyc M h) (hT : IsCyc T h) (hTBE : T = B * E) (hB : IsCyc B f)
    (hE : IsCyc E g) : ∃ B' E', M = B' * E' ∧ IsCyc B' f ∧ IsCyc E' g := by
  obtain ⟨Q, hQ⟩ := isCyc_conj hT hM
  have h1 : (Q : Matrix ι ι K) * (Q⁻¹ : GL ι K) = 1 := by simp
  have h2 : (Q⁻¹ : GL ι K) * (Q : Matrix ι ι K) = 1 := by simp
  refine ⟨Q * B * (Q⁻¹ : GL ι K), Q * E * (Q⁻¹ : GL ι K), ?_, isCyc_conjM _ _ h1 h2 hB,
    isCyc_conjM _ _ h1 h2 hE⟩
  rw [hQ, hTBE]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((Q⁻¹ : GL ι K) : Matrix ι ι K), h2, Matrix.one_mul]

end CFSG.LeanEval.Ore.GLNielsen
