module

public import LeanEval.Ore.Lie.GLNielsen.MrOne1
public import LeanEval.Ore.Lie.GLCore.ExcConj
public import Mathlib.RingTheory.Localization.FractionRing
public import LeanEval.Ore.Lie.PSU.Small2.Defs
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# N5 `mr_one`, part 2: structure of a non-primary rank-one perturbation of a scalar
-/

public section

namespace CFSG.LeanEval.Ore.GLNielsen

open Polynomial Matrix CFSG.LeanEval.Ore.GLCore CFSG.LeanEval.Ore.SUn.Small2

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem det_field_rank_one [Nonempty ι] {F : Type*} [Field F] (t : F) (ht : t ≠ 0) (u v : ι → F) :
    (t • (1 : Matrix ι ι F) + replicateCol Unit u * replicateRow Unit v).det =
      t ^ (Fintype.card ι - 1) * (t + v ⬝ᵥ u) := by
  have hu : IsUnit (t • (1 : Matrix ι ι F)).det := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one]; exact (ht.isUnit).pow _
  rw [Matrix.det_add_replicateCol_mul_replicateRow hu u v]
  have hinv : (t • (1 : Matrix ι ι F))⁻¹ = t⁻¹ • 1 := by
    apply Matrix.inv_eq_right_inv
    rw [smul_mul_smul_comm, Matrix.one_mul, mul_inv_cancel₀ ht, one_smul]
  rw [hinv, Matrix.det_smul, Matrix.det_one, mul_one, Matrix.det_unique]
  have h1 : (1 + replicateRow Unit v * (t⁻¹ • (1 : Matrix ι ι F)) * replicateCol Unit u : Matrix Unit Unit F)
      default default = 1 + t⁻¹ * (v ⬝ᵥ u) := by
    simp [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, Finset.mul_sum, dotProduct]
  rw [h1]
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card ι = k + 1 := ⟨Fintype.card ι - 1, by
    have : 0 < Fintype.card ι := Fintype.card_pos
    omega⟩
  rw [hk, Nat.add_sub_cancel]
  field_simp
  ring

/-- `det (t • 1 + u vᵀ) = t^{n-1} (t + v ⬝ u)` over a domain, `t ≠ 0`. -/
theorem det_smul_one_add_vecMulVec [Nonempty ι] {R : Type*} [CommRing R] [IsDomain R] (t : R)
    (ht : t ≠ 0) (u v : ι → R) :
    (t • (1 : Matrix ι ι R) + vecMulVec u v).det = t ^ (Fintype.card ι - 1) * (t + v ⬝ᵥ u) := by
  classical
  let F := FractionRing R
  have hinj : Function.Injective (algebraMap R F) := IsFractionRing.injective R F
  apply hinj
  have ht' : algebraMap R F t ≠ 0 := by
    intro h; exact ht (hinj (by rw [h, map_zero]))
  have hmap : (algebraMap R F).mapMatrix (t • (1 : Matrix ι ι R) + vecMulVec u v) =
      (algebraMap R F t) • (1 : Matrix ι ι F) + replicateCol Unit (fun i => algebraMap R F (u i)) *
        replicateRow Unit (fun i => algebraMap R F (v i)) := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
      vecMulVec_apply, Matrix.one_apply, smul_eq_mul, Matrix.mul_apply, Matrix.replicateCol_apply,
      Matrix.replicateRow_apply, Finset.univ_unique, Finset.sum_singleton, map_add, map_mul]
    by_cases hij : i = j <;> simp [hij]
  have := det_field_rank_one (ι := ι) (algebraMap R F t) ht' (fun i => algebraMap R F (u i))
    (fun i => algebraMap R F (v i))
  rw [← hmap, ← RingHom.map_det] at this
  rw [this]
  simp [dotProduct, map_sum]

/-- A non-primary-free rank-one perturbation of a scalar is a transvection-type element. -/
theorem rank_one_struct (hn : 2 ≤ Fintype.card ι) {M : Matrix ι ι K} {c : K}
    (hr : (M - c • 1).rank = 1) (hM : ¬ NonPrimary M) :
    ∃ a φ : ι → K, a ≠ 0 ∧ φ ≠ 0 ∧ φ ⬝ᵥ a = 0 ∧ M = c • 1 + vecMulVec a φ := by
  obtain ⟨a, φ, ha, hφ, hMe⟩ := GLCore.exists_vecMulVec_of_rank_eq_one _ hr
  have hM' : M = c • 1 + vecMulVec a φ := by rw [← hMe]; abel
  refine ⟨a, φ, ha, hφ, ?_, hM'⟩
  by_contra hτ
  apply hM
  haveI : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hcm : M.charmatrix = (X - C c) • (1 : Matrix ι ι K[X]) +
      vecMulVec (fun i => -(C (a i))) (fun i => C (φ i)) := by
    refine Matrix.ext fun i j => ?_
    rw [Matrix.charmatrix_apply, hM']
    by_cases hij : i = j <;>
      simp [hij, Matrix.one_apply, vecMulVec_apply, Matrix.diagonal_apply, sub_mul, map_add, map_mul]
    · ring
  have hcp : M.charpoly = (X - C c) ^ (Fintype.card ι - 1) * (X - C (c + φ ⬝ᵥ a)) := by
    rw [Matrix.charpoly, hcm, det_smul_one_add_vecMulVec _ (X_sub_C_ne_zero c)]
    congr 1
    simp only [dotProduct, map_add, Finset.sum_neg_distrib, map_sum]
    simp only [mul_neg, map_mul, Finset.sum_neg_distrib]
    ring
  refine ⟨(X - C c) ^ (Fintype.card ι - 1), X - C (c + φ ⬝ᵥ a), ?_, ?_, ?_, hcp⟩
  · refine IsCoprime.pow_left (isCoprime_X_sub_C_of_isUnit_sub ?_)
    rw [sub_add_cancel_left]; exact isUnit_iff_ne_zero.2 (neg_ne_zero.2 hτ)
  · rw [natDegree_pow, natDegree_X_sub_C]; omega
  · rw [natDegree_X_sub_C]; exact one_pos

end CFSG.LeanEval.Ore.GLNielsen
