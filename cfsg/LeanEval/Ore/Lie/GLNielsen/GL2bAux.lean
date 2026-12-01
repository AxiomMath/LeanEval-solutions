module

public import LeanEval.Ore.Lie.GLNielsen.GL2
public import LeanEval.Ore.Lie.GLCore.Master

/-!
# `gl2_factor` (b) helpers: reciprocal of a quadratic, nonscalar tests, eigenvalue-one transvections
-/

public section

namespace CFSG.LeanEval.Ore.GLNielsen

open Matrix Polynomial CFSG.LeanEval.Ore.GLCore CFSG.LeanEval.Ore.SUn.Small2

variable {K : Type*} [Field K]

theorem frev_quad {f : K[X]} (hm : f.Monic) (hd : f.natDegree = 2) (h0 : f.coeff 0 ≠ 0) :
    frev f = X ^ 2 - C (-f.coeff 1 * (f.coeff 0)⁻¹) * X + C (f.coeff 0)⁻¹ := by
  have h2 : f.coeff 2 = 1 := by
    have := hm.coeff_natDegree; rwa [hd] at this
  ext n
  unfold frev
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_reverse, hd]
  rcases n with _ | _ | _ | n
  · rw [Polynomial.revAt_le (by omega)]; simp [h2]
  · rw [Polynomial.revAt_le (by omega)]; simp [coeff_X, mul_comm]
  · rw [Polynomial.revAt_le (by omega)]; simp [coeff_X, h0]
  · rw [Polynomial.revAt_eq_self_of_lt (by omega),
      Polynomial.coeff_eq_zero_of_natDegree_lt (show f.natDegree < n + 1 + 1 + 1 by omega)]
    simp [coeff_X, coeff_C, coeff_X_pow]

theorem nonscalar_of_01 (A : Matrix (Fin 2) (Fin 2) K) (h : A 0 1 ≠ 0) : ¬ ∃ c : K, A = c • 1 := by
  rintro ⟨c, hc⟩
  have := congrFun (congrFun hc 0) 1
  simp at this; exact h this

theorem isCyc_fin_two_of (A : Matrix (Fin 2) (Fin 2) K) (τ m : K) (h : ¬ ∃ c : K, A = c • 1)
    (ht : A.trace = τ) (hd : A.det = m) : IsCyc A (X ^ 2 - C τ * X + C m) := by
  have hc : A.charpoly = X ^ 2 - C τ * X + C m := by rw [Matrix.charpoly_fin_two, ht, hd]
  have := isCyc_charpoly_of_nonscalar A h
  rwa [hc] at this

theorem rank_pos_of_ne_zero {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n K)
    (h : A ≠ 0) : 0 < A.rank := by
  obtain ⟨i, j, hij⟩ : ∃ i j, A i j ≠ 0 := by
    by_contra hc; push Not at hc; exact h (by ext i j; exact hc i j)
  have hr : A.rank = Module.finrank K (LinearMap.range A.mulVecLin) := rfl
  rw [hr]
  apply Module.finrank_pos_iff_exists_ne_zero.mpr
  refine ⟨⟨A *ᵥ Pi.single j 1, ⟨Pi.single j 1, rfl⟩⟩, fun h0 => hij ?_⟩
  have := congrFun (congrArg Subtype.val h0) i
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this

/-- a non-scalar determinant-one matrix with eigenvalue one is a transvection -/
theorem isTransv_of_eig {N : Matrix (Fin 2) (Fin 2) K} (hN : ¬ ∃ c : K, N = c • 1)
    (hd : N.det = 1) (he : (N - 1).det = 0) : IsTransv N := by
  rw [Matrix.det_fin_two] at hd he
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)] at he
  have h2 : N 0 0 + N 1 1 = 2 := by linear_combination hd - he
  refine ⟨?_, ?_⟩
  · have h1 : 0 < (N - 1).rank := by
      apply rank_pos_of_ne_zero
      intro h0; apply hN; refine ⟨1, ?_⟩
      rw [one_smul]; exact sub_eq_zero.1 h0
    have h3 : (N - 1).rank < 2 := by
      by_contra hc
      have := det_ne_zero_of_two_le_rank (N - 1) (by omega)
      apply this
      rw [Matrix.det_fin_two]
      simpa using he
    omega
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply]
    · linear_combination (-1) * hd + (N 0 0) * h2
    · linear_combination (N 0 1) * h2
    · linear_combination (N 1 0) * h2
    · linear_combination (-1) * hd + (N 1 1) * h2

end CFSG.LeanEval.Ore.GLNielsen
