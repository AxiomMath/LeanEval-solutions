module

public import LeanEval.Ore.Lie.GLCore.Bridge
public import LeanEval.Ore.Lie.PSL.CyclicFactor
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
Cyclicity from a Krylov determinant, and the `3 × 3` characteristic polynomial.
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Small2.Q3

open Matrix Polynomial CFSG.LeanEval.Ore

variable {K : Type*} [Field K]

theorem minpoly_eq_charpoly_of_krylov {m : ℕ} {M : Matrix (Fin m) (Fin m) K} {v : Fin m → K}
    (hv : IsUnit (krylovMat M v)) : minpoly K M = M.charpoly := by
  have hq0 : minpoly K M ≠ 0 := minpoly.ne_zero ⟨M.charpoly, M.charpoly_monic, Matrix.aeval_self_charpoly M⟩
  have hdvd := Matrix.minpoly_dvd_charpoly M
  have hdeg : M.charpoly.natDegree = m := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  by_contra hne
  have hlt : (minpoly K M).natDegree < m := by
    by_contra hge
    push Not at hge
    exact hne (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic ⟨M.charpoly,
      M.charpoly_monic, Matrix.aeval_self_charpoly M⟩) M.charpoly_monic hdvd (by omega)).symm
  have hz : aeval M (minpoly K M) = 0 := minpoly.aeval K M
  rw [aeval_eq_sum_range' hlt] at hz
  have hk : krylovMat M v *ᵥ (fun k : Fin m => (minpoly K M).coeff k) = 0 := by
    have h1 : (∑ k ∈ Finset.range m, (minpoly K M).coeff k • M ^ k) *ᵥ v = 0 := by
      rw [hz, Matrix.zero_mulVec]
    rw [Matrix.sum_mulVec] at h1
    ext i
    have h2 := congrFun h1 i
    simp only [Matrix.smul_mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h2
    rw [← Fin.sum_univ_eq_sum_range (fun k => (minpoly K M).coeff k * (M ^ k *ᵥ v) i) m] at h2
    simp only [Matrix.mulVec, dotProduct, krylovMat, Matrix.of_apply, Pi.zero_apply]
    rw [← h2]
    exact Finset.sum_congr rfl fun k _ => by
      simp only [Matrix.mulVec, dotProduct]; ring
  have hc : (fun k : Fin m => (minpoly K M).coeff k) = 0 :=
    (Matrix.mulVec_injective_iff_isUnit.2 hv) (by rw [hk, Matrix.mulVec_zero])
  apply hq0
  ext n
  rw [Polynomial.coeff_zero]
  by_cases hn : n < m
  · exact congrFun hc ⟨n, hn⟩
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem isCyc_of_krylov {m : ℕ} {M : Matrix (Fin m) (Fin m) K} {v : Fin m → K}
    {f : K[X]} (hf : M.charpoly = f) (hv : IsUnit (krylovMat M v)) :
    CFSG.LeanEval.Ore.GLCore.IsCyc M f :=
  ⟨hf, (minpoly_eq_charpoly_of_krylov hv).trans hf⟩

/-- monic cubic with given coefficients -/
@[expose] noncomputable def cubic (a0 a1 a2 : K) : K[X] := X ^ 3 + C a2 * X ^ 2 + C a1 * X + C a0

theorem charpoly_fin3 (M : Matrix (Fin 3) (Fin 3) K) :
    M.charpoly = X ^ 3 - C (M 0 0 + M 1 1 + M 2 2) * X ^ 2 +
      C (M 0 0 * M 1 1 - M 0 1 * M 1 0 + (M 0 0 * M 2 2 - M 0 2 * M 2 0) +
        (M 1 1 * M 2 2 - M 1 2 * M 2 1)) * X - C M.det := by
  rw [Matrix.charpoly, Matrix.det_fin_three, Matrix.det_fin_three]
  simp [Matrix.charmatrix_apply, Matrix.one_apply, Matrix.scalar_apply, Matrix.diagonal]
  ring

theorem charpoly_eq_cubic (M : Matrix (Fin 3) (Fin 3) K) {a0 a1 a2 : K}
    (ht : M 0 0 + M 1 1 + M 2 2 = -a2)
    (hs : M 0 0 * M 1 1 - M 0 1 * M 1 0 + (M 0 0 * M 2 2 - M 0 2 * M 2 0) +
        (M 1 1 * M 2 2 - M 1 2 * M 2 1) = a1) (hd : M.det = -a0) :
    M.charpoly = cubic a0 a1 a2 := by
  rw [charpoly_fin3, ht, hs, hd, cubic]
  simp only [map_neg]
  ring

end CFSG.LeanEval.Ore.SUn.Small2.Q3
