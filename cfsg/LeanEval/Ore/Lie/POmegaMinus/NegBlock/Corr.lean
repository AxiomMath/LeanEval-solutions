module

public import LeanEval.Ore.Lie.POmegaMinus.NegBlock.Iso

/-!
# The correcting reflection `c = 1 - u uᵀ` in one hyperbolic plane (commutes with `x`)
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix

variable {K : Type} [Field K] {b c d : K} {k : ℕ}

/-- `e_j + f_j` in plane `j`. -/
@[expose] def uvec (k : ℕ) (j : Fin (k + k)) : Idx (k + k) → K :=
  fun i => if i = .inl j ∨ i = .inr (.inl j) then 1 else 0

/-- The reflection in `uvec j` (a vector of norm `1`). -/
@[expose] def cM (k : ℕ) (j : Fin (k + k)) : Matrix (Idx (k + k)) (Idx (k + k)) K :=
  1 - Matrix.vecMulVec (uvec k j) (uvec k j)

theorem uvec_dot_vec (j : Fin (k + k)) (v : Idx (k + k) → K) :
    uvec k j ⬝ᵥ v = v (.inl j) + v (.inr (.inl j)) := by
  simp [dotProduct, uvec, Fintype.sum_sum_type]

theorem uvec_dot (j : Fin (k + k)) : uvec (K := K) k j ⬝ᵥ uvec k j = 2 := by
  rw [uvec_dot_vec]
  simp [uvec]
  norm_num

theorem cM_apply (j : Fin (k + k)) (v : Idx (k + k)) (w : Idx (k + k) → K) :
    (cM k j *ᵥ w) v = w v - uvec k j v * (w (.inl j) + w (.inr (.inl j))) := by
  rw [← uvec_dot_vec]
  simp [cM, Matrix.sub_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul, mul_comm]

theorem cM_mulVec (j : Fin (k + k)) (w : Idx (k + k) → K) :
    cM k j *ᵥ w = w - (uvec k j ⬝ᵥ w) • uvec k j := by
  funext a
  rw [cM_apply, uvec_dot_vec]
  simp [mul_comm]

theorem cM_sq (j : Fin (k + k)) : cM (K := K) k j * cM k j = 1 := by
  refine Matrix.ext_of_mulVec_single fun i => ?_
  rw [← Matrix.mulVec_mulVec, one_mulVec, cM_mulVec, cM_mulVec]
  have hw : uvec (K := K) k j ⬝ᵥ ((Pi.single i (1 : K) : Idx (k + k) → K) -
      (uvec k j ⬝ᵥ (Pi.single i (1 : K) : Idx (k + k) → K)) • uvec k j) =
      -(uvec k j ⬝ᵥ (Pi.single i (1 : K) : Idx (k + k) → K)) := by
    rw [uvec_dot_vec, uvec_dot_vec]
    simp [uvec]
  rw [hw, neg_smul, sub_neg_eq_add, sub_add_cancel]

theorem det_cM (j : Fin (k + k)) : (cM (K := K) k j).det = -1 := by
  have e : cM (K := K) k j =
      1 + @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid
        (Matrix.replicateCol Unit (-(uvec k j))) (Matrix.replicateRow Unit (uvec k j)) := by
    ext a b
    simp [cM, Matrix.vecMulVec, Matrix.mul_apply, sub_eq_add_neg]
  rw [e, Matrix.det_one_add_replicateCol_mul_replicateRow, dotProduct_neg, uvec_dot]
  ring

theorem Q_cM (j : Fin (k + k)) (v : Idx (k + k) → K) :
    Q (k + k) K b c (cM k j *ᵥ v) = Q (k + k) K b c v := by
  rw [Q_eq', Q_eq']
  have he : (cM k j *ᵥ v) (.inl j) = - v (.inr (.inl j)) := by
    rw [cM_apply]; simp [uvec]
  have hf : (cM k j *ᵥ v) (.inr (.inl j)) = - v (.inl j) := by
    rw [cM_apply]; simp [uvec]
  have hm0 : (cM k j *ᵥ v) (.inr (.inr 0)) = v (.inr (.inr 0)) := by
    rw [cM_apply]; simp [uvec]
  have hm1 : (cM k j *ᵥ v) (.inr (.inr 1)) = v (.inr (.inr 1)) := by
    rw [cM_apply]; simp [uvec]
  have ho : ∀ a, a ≠ j → (cM k j *ᵥ v) (.inl a) = v (.inl a) ∧
      (cM k j *ᵥ v) (.inr (.inl a)) = v (.inr (.inl a)) := by
    intro a ha
    constructor <;> (rw [cM_apply]; simp [uvec, ha])
  rw [hm0, hm1]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : a = j
  · subst ha; rw [he, hf]; ring
  · rw [(ho a ha).1, (ho a ha).2]

theorem xM_cM_vec (j : Fin (k + k)) (v : Idx (k + k) → K) :
    xM k b c d *ᵥ (cM k j *ᵥ v) = cM k j *ᵥ (xM k b c d *ᵥ v) := by
  funext a
  rcases a with a | a | a
  · rw [xM_inl, cM_apply, cM_apply, xM_inl, xM_inl, xM_inr_inl]
    by_cases ha : a = j
    · subst ha; simp [uvec]
    · simp [uvec, ha]
  · rw [xM_inr_inl, cM_apply, cM_apply, xM_inr_inl, xM_inl, xM_inr_inl]
    by_cases ha : a = j
    · subst ha; simp [uvec]
    · simp [uvec, ha]
  · fin_cases a
    · simp only [Fin.zero_eta, Fin.isValue]
      simp only [xM_mid0, xM_mid1, cM_apply]
      simp [uvec]
    · simp only [Fin.mk_one, Fin.isValue]
      simp only [xM_mid0, xM_mid1, cM_apply]
      simp [uvec]

theorem xM_cM_comm (j : Fin (k + k)) : xM k b c d * cM k j = cM k j * xM k b c d := by
  refine Matrix.ext_of_mulVec_single fun i => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  exact xM_cM_vec j _

end CFSG.LeanEval.Ore.OmegaMinus
