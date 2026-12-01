module

public import LeanEval.Ore.Lie.GLNielsen.GL2Aux
public import LeanEval.Ore.Lie.GLCore.GowQuad

/-!
# `gl2_factor` (a): `2 × 2` factorisation with a split `f` with distinct roots (piece S2a)
-/

public section

namespace CFSG.LeanEval.Ore.GLNielsen

open Matrix Polynomial CFSG.LeanEval.Ore.GLCore CFSG.LeanEval.Ore.SUn.Small2

variable {K : Type*} [Field K]

theorem charpoly_eq_of_tr_det (A B : Matrix (Fin 2) (Fin 2) K) (ht : A.trace = B.trace)
    (hd : A.det = B.det) : A.charpoly = B.charpoly := by
  rw [Matrix.charpoly_fin_two, Matrix.charpoly_fin_two, ht, hd]

theorem gl2_factor_a (α β : K) (hαβ : α ≠ β) (f g : K[X]) (hf : f = (X - C α) * (X - C β))
    (hg : g.Monic) (hgd : g.natDegree = 2) (hg0 : g.coeff 0 ≠ 0) (M : Matrix (Fin 2) (Fin 2) K)
    (hM : ¬ ∃ c : K, M = c • 1) (hdet : M.det = f.coeff 0 * g.coeff 0) :
    ∃ B E : Matrix (Fin 2) (Fin 2) K, M = B * E ∧ IsCyc B f ∧ IsCyc E g := by
  have hf0 : f.coeff 0 = α * β := by
    rw [hf, Polynomial.coeff_zero_eq_eval_zero]; simp
  have hfq : f = X ^ 2 - C (α + β) * X + C (α * β) := by
    rw [hf]; simp only [map_add, map_mul]; ring
  have hgq := monic_quad_form hg hgd
  set g0 := g.coeff 0 with hg0d
  set g1 := g.coeff 1 with hg1d
  set μ := M.trace + β * g1 with hμ
  set B : Matrix (Fin 2) (Fin 2) K := !![α, 0; μ, β] with hBd
  set E : Matrix (Fin 2) (Fin 2) K := !![0, 1; -g0, -g1] with hEd
  set T : Matrix (Fin 2) (Fin 2) K := !![0, α; β * -g0, β * -g1 + μ] with hTd
  have hBE : T = B * E := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hBd, hEd, hTd, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hBc : IsCyc B f := by
    have hc : B.charpoly = f := by
      rw [Matrix.charpoly_fin_two, hfq]; simp [hBd, Matrix.trace_fin_two, Matrix.det_fin_two]
    have := isCyc_charpoly_of_nonscalar B (by
      rintro ⟨c, hc⟩
      have h1 := congrFun (congrFun hc 0) 0
      have h2 := congrFun (congrFun hc 1) 1
      simp [hBd] at h1 h2
      exact hαβ (h1.trans h2.symm))
    rwa [hc] at this
  have hEc : IsCyc E g := by
    have hc : E.charpoly = g := by
      rw [Matrix.charpoly_fin_two, hgq]; simp [hEd, Matrix.trace_fin_two, Matrix.det_fin_two]
    have := isCyc_charpoly_of_nonscalar E (by
      rintro ⟨c, hc⟩
      have h1 := congrFun (congrFun hc 0) 1
      simp [hEd] at h1)
    rwa [hc] at this
  have hTcp : T.charpoly = M.charpoly := by
    apply charpoly_eq_of_tr_det
    · simp [hTd, hμ, Matrix.trace_fin_two]
    · rw [hdet, hf0]; simp [hTd, Matrix.det_fin_two]; ring
  have hTn : ¬ ∃ c : K, T = c • 1 := by
    rintro ⟨c, hc⟩
    have h1 := congrFun (congrFun hc 0) 1
    have h2 := congrFun (congrFun hc 1) 0
    simp [hTd] at h1 h2
    rcases h2 with h2 | h2
    · apply hαβ; rw [h1, h2]
    · exact hg0 h2
  have hTc : IsCyc T M.charpoly := by
    have := isCyc_charpoly_of_nonscalar T hTn
    rwa [hTcp] at this
  exact factor_of_similar (isCyc_charpoly_of_nonscalar M hM) hTc hBE hBc hEc

end CFSG.LeanEval.Ore.GLNielsen
