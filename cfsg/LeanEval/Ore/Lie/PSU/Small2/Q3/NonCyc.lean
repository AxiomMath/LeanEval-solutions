module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.Algebra.Polynomial.FieldDivision

/-!
A nonscalar `3 × 3` matrix that is not cyclic (`minpoly ≠ charpoly`) has a rank-one shift `M - c`.
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Small2.Q3

open Matrix Polynomial

variable {K : Type*} [Field K]

theorem rank_pos_of_ne_zero {n : ℕ} {R : Matrix (Fin n) (Fin n) K} (h : R ≠ 0) : 0 < R.rank := by
  rw [Nat.pos_iff_ne_zero]
  intro h0
  apply h
  have h1 : Module.finrank K (LinearMap.range R.mulVecLin) = 0 := h0
  have h2 : LinearMap.range R.mulVecLin = ⊥ := Submodule.finrank_eq_zero.1 h1
  ext i j
  have : R.mulVecLin (Pi.single j 1) ∈ LinearMap.range R.mulVecLin := LinearMap.mem_range_self _ _
  rw [h2, Submodule.mem_bot, Matrix.mulVecLin_apply, Matrix.mulVec_single_one] at this
  simpa using congrFun this i

theorem rank_add_le_of_mul_eq_zero {n : ℕ} {R S : Matrix (Fin n) (Fin n) K} (h : R * S = 0) :
    R.rank + S.rank ≤ n := by
  have hle : LinearMap.range S.mulVecLin ≤ LinearMap.ker R.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, h, Matrix.zero_mulVec]
  have h1 := Submodule.finrank_mono hle
  have h2 := LinearMap.finrank_range_add_finrank_ker R.mulVecLin
  have h3 : Module.finrank K (Fin n → K) = n := by simp
  unfold Matrix.rank
  omega

theorem aeval_mulVec_eigen {n : ℕ} (M : Matrix (Fin n) (Fin n) K) (z : K) (v : Fin n → K)
    (hv : M *ᵥ v = z • v) (p : K[X]) : aeval M p *ᵥ v = p.eval z • v := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [add_mulVec, hp, hq, add_smul]
  | monomial k a =>
    have hk : ∀ k : ℕ, M ^ k *ᵥ v = z ^ k • v := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, ih, smul_smul, pow_succ, mul_comm]
    rw [aeval_monomial, eval_monomial, ← Algebra.smul_def, Matrix.smul_mulVec, hk, smul_smul]

theorem exists_rank_one_shift (M : Matrix (Fin 3) (Fin 3) K)
    (hns : ∀ c : K, M ≠ c • (1 : Matrix (Fin 3) (Fin 3) K)) (hnc : minpoly K M ≠ M.charpoly) :
    ∃ c : K, (M - c • (1 : Matrix (Fin 3) (Fin 3) K)).rank = 1 := by
  have hint : IsIntegral K M := ⟨M.charpoly, M.charpoly_monic, Matrix.aeval_self_charpoly M⟩
  set q := minpoly K M with hqdef
  have hqm : q.Monic := minpoly.monic hint
  have hdvd : q ∣ M.charpoly := Matrix.minpoly_dvd_charpoly M
  have hχdeg : M.charpoly.natDegree = 3 := by rw [Matrix.charpoly_natDegree_eq_dim]; simp
  have hq3 : q.natDegree < 3 := by
    by_contra h
    push Not at h
    exact hnc (eq_of_monic_of_dvd_of_natDegree_le hqm M.charpoly_monic hdvd (by omega)).symm
  have hq1 : 1 < q.natDegree := by
    by_contra h
    push Not at h
    have hpos : 0 < q.natDegree := minpoly.natDegree_pos hint
    have h1 : q.natDegree = 1 := by omega
    have hq' := hqm.eq_X_add_C h1
    apply hns (-(q.coeff 0))
    have h0 := minpoly.aeval K M
    rw [← hqdef, hq'] at h0
    simp only [map_add, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one] at h0
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left h0
  have hq2 : q.natDegree = 2 := by omega
  obtain ⟨r, hr⟩ := hdvd
  have hrm : r.Monic := Monic.of_mul_monic_left hqm (by rw [← hr]; exact M.charpoly_monic)
  have hrdeg : r.natDegree = 1 := by
    have := Monic.natDegree_mul hqm hrm
    rw [← hr] at this
    omega
  set z := -(r.coeff 0) with hz
  have hrz : r.eval z = 0 := by rw [hrm.eq_X_add_C hrdeg]; simp [hz]
  have hχz : M.charpoly.eval z = 0 := by rw [hr, eval_mul, hrz, mul_zero]
  rw [Matrix.eval_charpoly] at hχz
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hχz
  have hMv : M *ᵥ v = z • v := by
    rw [Matrix.sub_mulVec] at hv
    have : (Matrix.scalar (Fin 3) z) *ᵥ v = z • v := by
      simp [Matrix.scalar_apply, Matrix.mulVec_diagonal, funext_iff]
    rw [this] at hv
    exact (sub_eq_zero.1 hv).symm
  have hqz : q.eval z = 0 := by
    have h1 := aeval_mulVec_eigen M z v hMv q
    rw [hqdef, minpoly.aeval K M, Matrix.zero_mulVec] at h1
    exact (smul_eq_zero.1 h1.symm).resolve_right hv0
  set s := q /ₘ (X - C z) with hsdef
  have hqs : (X - C z) * s = q := mul_divByMonic_eq_iff_isRoot.2 hqz
  have hsm : s.Monic := Monic.of_mul_monic_left (monic_X_sub_C z) (by rw [hqs]; exact hqm)
  have hsdeg : s.natDegree = 1 := by
    have := Monic.natDegree_mul (monic_X_sub_C z) hsm
    rw [hqs, natDegree_X_sub_C] at this
    omega
  set b := -(s.coeff 0) with hb
  have hs : s = X - C b := by rw [hsm.eq_X_add_C hsdeg]; simp [hb, sub_eq_add_neg]
  have hprod : (M - z • (1 : Matrix (Fin 3) (Fin 3) K)) * (M - b • 1) = 0 := by
    have h0 := minpoly.aeval K M
    rw [← hqdef, ← hqs, hs, map_mul] at h0
    simpa [Algebra.algebraMap_eq_smul_one] using h0
  have hz0 : M - z • (1 : Matrix (Fin 3) (Fin 3) K) ≠ 0 := fun h => hns z (sub_eq_zero.1 h)
  have hb0 : M - b • (1 : Matrix (Fin 3) (Fin 3) K) ≠ 0 := fun h => hns b (sub_eq_zero.1 h)
  have hsum := rank_add_le_of_mul_eq_zero hprod
  have p1 := rank_pos_of_ne_zero hz0
  have p2 := rank_pos_of_ne_zero hb0
  by_cases h1 : (M - z • (1 : Matrix (Fin 3) (Fin 3) K)).rank = 1
  · exact ⟨z, h1⟩
  · exact ⟨b, by omega⟩

end CFSG.LeanEval.Ore.SUn.Small2.Q3
