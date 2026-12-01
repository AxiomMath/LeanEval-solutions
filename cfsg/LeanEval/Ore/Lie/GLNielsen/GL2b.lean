module

public import LeanEval.Ore.Lie.GLNielsen.GL2c
public import LeanEval.Ore.Lie.GLCore.GowQuad

/-!
# `gl2_factor` (b): irreducible quadratic `f`, `g = frev f` (piece S2b)

Every non-scalar `M ∈ SL₂(K)` that is not a transvection is `B * E` with `B ~ f`, `E ~ frev f`,
provided `-M` is not a transvection either, unless `f.coeff 1 ≠ 0` (for `f = X² + m` and
`M = -(transvection)` there is no factorisation; in characteristic `2` the extra hypothesis
is the same as the first).
-/

public section

namespace CFSG.LeanEval.Ore.GLNielsen

open Matrix Polynomial CFSG.LeanEval.Ore.GLCore CFSG.LeanEval.Ore.SUn.Small2

variable {K : Type*} [Field K]

theorem gl2_factor_b [Finite K] {f : K[X]} (hirr : Irreducible f) (hm : f.Monic)
    (hd : f.natDegree = 2) (M : Matrix (Fin 2) (Fin 2) K) (hM : ¬ ∃ c : K, M = c • 1)
    (hdet : M.det = 1) (hT : ¬ IsTransv M) (hT' : f.coeff 1 ≠ 0 ∨ ¬ IsTransv (-M)) :
    ∃ B E : Matrix (Fin 2) (Fin 2) K, M = B * E ∧ IsCyc B f ∧ IsCyc E (frev f) := by
  have hm0 : f.coeff 0 ≠ 0 := coeff_zero_ne_of_irred hirr hd (le_refl 2)
  have hq := monic_quad_form hm hd
  have hfr := frev_quad hm hd hm0
  by_cases hev : ∃ l : K, (M - l • 1).det = 0
  swap
  · push Not at hev
    have hG : GoodG M := Or.inr fun c => by
      rw [Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (hev c)))]
      simp
    obtain ⟨B, E, hEu, hBE, hB, hE⟩ := gow_quad hirr hm hd M hdet hG
    refine ⟨B, E, hBE, hB, ?_⟩
    have := isCyc_inv_frev hE hm0
    rwa [Matrix.nonsing_inv_nonsing_inv E hEu] at this
  obtain ⟨l, hl⟩ := hev
  have hMc := isCyc_charpoly_of_nonscalar M hM
  have fin : ∀ T : Matrix (Fin 2) (Fin 2) K, T.charpoly = M.charpoly → (¬ ∃ c : K, T = c • 1) →
      Wit T (-f.coeff 1) (f.coeff 0) →
      ∃ B E : Matrix (Fin 2) (Fin 2) K, M = B * E ∧ IsCyc B f ∧ IsCyc E (frev f) := by
    intro T hTc hTn hw
    obtain ⟨B, E, hTBE, hB, hBt, hBd, hE, hEt, hEd⟩ := hw
    have hTcyc : IsCyc T M.charpoly := by
      have := isCyc_charpoly_of_nonscalar T hTn
      rwa [hTc] at this
    have hBc := isCyc_fin_two_of B (-f.coeff 1) (f.coeff 0) (nonscalar_of_or B hB) hBt hBd
    have hEc := isCyc_fin_two_of E _ _ (nonscalar_of_or E hE) hEt hEd
    rw [← hq] at hBc
    rw [hfr]
    exact factor_of_similar hMc hTcyc hTBE hBc hEc
  have hdet0 := hdet
  rw [Matrix.det_fin_two] at hdet
  simp only [Matrix.det_fin_two, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), smul_eq_mul, mul_one, mul_zero,
    sub_zero] at hl
  have hlt : l * l - l * (M 0 0 + M 1 1) + 1 = 0 := by
    linear_combination hl - hdet
  have hl0 : l ≠ 0 := by rintro rfl; simp at hlt
  have hτ := Matrix.trace_fin_two M
  by_cases hll : l * l = 1
  · have hl1 : l = 1 ∨ l = -1 := mul_self_eq_one_iff.1 hll
    have hone : l = 1 → False := by
      rintro rfl
      exact hT (isTransv_of_eig hM hdet0 (by
        simp only [Matrix.det_fin_two, Matrix.sub_apply, Matrix.one_apply_eq,
          Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
          Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), sub_zero]
        simpa using hl))
    rcases hl1 with h1 | h1
    · exact (hone h1).elim
    · by_cases h2 : (2 : K) = 0
      · exact (hone (by rw [h1]; linear_combination (-1 : K) * h2)).elim
      · have hneg : f.coeff 1 ≠ 0 := by
          rcases hT' with h | hnt
          · exact h
          · exfalso; apply hnt
            subst h1
            refine isTransv_of_eig ?_ ?_ ?_
            · rintro ⟨c, hc⟩; exact hM ⟨-c, by rw [neg_smul, ← hc, neg_neg]⟩
            · simp [Matrix.det_neg, hdet0]
            · simp only [Matrix.det_fin_two, Matrix.sub_apply, Matrix.neg_apply, Matrix.one_apply_eq,
                Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
                Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)]
              linear_combination hl
        subst h1
        refine fin !![-1, 1; 0, -1] ?_ (nonscalar_of_or _ (Or.inl (by simp))) ?_
        · apply charpoly_eq_of_tr_det
          · simp [Matrix.trace_fin_two]; first | linear_combination hlt | linear_combination (-1 : K) * hlt
          · simp [Matrix.det_fin_two, hdet0]
        · exact wit_neg _ _ h2 (neg_ne_zero.2 hneg) hm0
  · have hl2 : l⁻¹ ≠ l := by
      intro h; apply hll; have := mul_inv_cancel₀ hl0; rwa [h] at this
    refine fin !![l, 0; 0, l⁻¹] ?_ ?_ (wit_diag l _ _ hl0 hll hm0)
    · apply charpoly_eq_of_tr_det
      · simp [Matrix.trace_fin_two]; field_simp; first | linear_combination hlt | linear_combination (-1 : K) * hlt
      · simp [Matrix.det_fin_two, hl0, hdet0]
    · rintro ⟨c, hc⟩
      have h1 := congrFun (congrFun hc 0) 0
      have h2 := congrFun (congrFun hc 1) 1
      simp at h1 h2
      exact hl2 (h2.trans h1.symm)


end CFSG.LeanEval.Ore.GLNielsen
