module

public import LeanEval.Ore.Sporadic.M3B.L3B.L3Bres9Defs
public import LeanEval.Ore.Sporadic.M3B.L3B.L3Bres9NF2
public import LeanEval.Ore.Sporadic.M3B.L3B.L3Bres9NF5Defs

/-!
# Conjugation invariance of the `(A, D)` pair-cover statement

`PairHyp` / `PairConcl` are the hypotheses / conclusion of `pair_cover_data`
(`L3Bres9NF4`).  Both are invariant under `A ↦ c A c⁻¹`, `D ↦ c D c⁻¹`, `b ↦ b ᵥ* c⁻¹`
for `c ∈ ρ(H0)`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Open
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.LeanEval.Ore.M3B
open scoped Matrix

open CFSG.Monster.B.Pinned

section Conj

variable (c : GL (Fin 12) (ZMod 3))

private theorem cm_mul_inv :
    (c : Matrix (Fin 12) (Fin 12) (ZMod 3)) * ((c⁻¹ : GL (Fin 12) (ZMod 3)) :
      Matrix (Fin 12) (Fin 12) (ZMod 3)) = 1 := by
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one]

private theorem cm_inv_mul :
    ((c⁻¹ : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) *
      (c : Matrix (Fin 12) (Fin 12) (ZMod 3)) = 1 := by
  rw [← Units.val_mul, inv_mul_cancel, Units.val_one]

private theorem cm_conj (g : GL (Fin 12) (ZMod 3)) :
    ((c * g * c⁻¹ : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) =
      (c : Matrix (Fin 12) (Fin 12) (ZMod 3)) * g *
        ((c⁻¹ : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) := by
  simp [Units.val_mul]

private theorem vm_conj (v : Fin 12 → ZMod 3) (X : Matrix (Fin 12) (Fin 12) (ZMod 3)) :
    (v ᵥ* ((c⁻¹ : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3))) ᵥ*
      ((c : Matrix (Fin 12) (Fin 12) (ZMod 3)) * X *
        ((c⁻¹ : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3))) =
      (v ᵥ* X) ᵥ* ((c⁻¹ : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) := by
  rw [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    cm_inv_mul, Matrix.one_mul]

private theorem vm_conj_zero (v : Fin 12 → ZMod 3) :
    v ᵥ* ((c⁻¹ : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) = 0 ↔ v = 0 := by
  constructor
  · intro h
    have := congrArg (fun w => w ᵥ* (c : Matrix (Fin 12) (Fin 12) (ZMod 3))) h
    simpa [Matrix.vecMul_vecMul, cm_inv_mul] using this
  · rintro rfl; simp

private theorem vm_conj_inj (v w : Fin 12 → ZMod 3) :
    v ᵥ* ((c⁻¹ : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) =
      w ᵥ* ((c⁻¹ : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) ↔ v = w := by
  rw [← sub_eq_zero, ← Matrix.sub_vecMul, vm_conj_zero, sub_eq_zero]

private theorem conj_pow_mat (g : GL (Fin 12) (ZMod 3)) (k : ℕ) :
    ((c * g * c⁻¹ : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) ^ k =
      (c : Matrix (Fin 12) (Fin 12) (ZMod 3)) * (g : Matrix (Fin 12) (Fin 12) (ZMod 3)) ^ k *
        ((c⁻¹ : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) := by
  rw [← Units.val_pow_eq_pow_val, conj_pow, cm_conj, Units.val_pow_eq_pow_val]

theorem mfix_add_rank (A : GL (Fin 12) (ZMod 3)) :
    mfix A + Matrix.rank ((A : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) = 12 := by
  rw [mfix_eq_finrank_ker, Matrix.rank]
  have := LinearMap.finrank_range_add_finrank_ker
    (Matrix.toLin' ((A : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1))
  simp at this
  rw [Matrix.toLin'_apply'] at *
  omega

private theorem rank_conj (X : Matrix (Fin 12) (Fin 12) (ZMod 3)) :
    Matrix.rank ((c : Matrix (Fin 12) (Fin 12) (ZMod 3)) * X *
      ((c⁻¹ : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3))) = Matrix.rank X := by
  have h1 : IsUnit (c : Matrix (Fin 12) (Fin 12) (ZMod 3)).det :=
    (Matrix.isUnits_det_units c)
  have h2 : IsUnit ((c⁻¹ : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)).det :=
    (Matrix.isUnits_det_units c⁻¹)
  rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ h2, Matrix.rank_mul_eq_right_of_isUnit_det _ _ h1]

/-- `mfix` is conjugation invariant. -/
theorem mfix_conj (g : GL (Fin 12) (ZMod 3)) : mfix (c * g * c⁻¹) = mfix g := by
  have h1 := mfix_add_rank (c * g * c⁻¹)
  have h2 := mfix_add_rank g
  have : ((c * g * c⁻¹ : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1 =
      (c : Matrix (Fin 12) (Fin 12) (ZMod 3)) * ((g : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) *
        ((c⁻¹ : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) := by
    rw [cm_conj, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, cm_mul_inv]
  rw [this, rank_conj] at h1
  omega

private theorem conj_mul (X Y : Matrix (Fin 12) (Fin 12) (ZMod 3)) :
    (c : Matrix (Fin 12) (Fin 12) (ZMod 3)) * X *
      ((c⁻¹ : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) *
      ((c : Matrix (Fin 12) (Fin 12) (ZMod 3)) * Y *
      ((c⁻¹ : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3))) =
    (c : Matrix (Fin 12) (Fin 12) (ZMod 3)) * (X * Y) *
      ((c⁻¹ : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc _ (c : Matrix (Fin 12) (Fin 12) (ZMod 3)), cm_inv_mul, Matrix.one_mul]

/-- `cubeQ` is invariant under conjugation by `ρ(H0)`. -/
theorem cubeQ_conj (hc : c ∈ rhoH0.range) (A : Matrix (Fin 12) (Fin 12) (ZMod 3))
    (b : Fin 12 → ZMod 3) :
    cubeQ ((c : Matrix (Fin 12) (Fin 12) (ZMod 3)) * A *
      ((c⁻¹ : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)))
      (b ᵥ* ((c⁻¹ : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3))) = cubeQ A b := by
  obtain ⟨g, hg⟩ := hc
  have hM : (c : Matrix (Fin 12) (Fin 12) (ZMod 3)) * tbM *
      (c : Matrix (Fin 12) (Fin 12) (ZMod 3)).transpose = tbM := by
    rw [← hg]; exact rhoH0_mult g
  have hM' : ((c⁻¹ : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) * tbM *
      ((c⁻¹ : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)).transpose = tbM := by
    calc _ = ((c⁻¹ : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) *
          ((c : Matrix (Fin 12) (Fin 12) (ZMod 3)) * tbM *
            (c : Matrix (Fin 12) (Fin 12) (ZMod 3)).transpose) *
          ((c⁻¹ : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)).transpose := by
          rw [hM]
      _ = (((c⁻¹ : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) *
            (c : Matrix (Fin 12) (Fin 12) (ZMod 3))) * tbM *
          ((c : Matrix (Fin 12) (Fin 12) (ZMod 3)).transpose *
            ((c⁻¹ : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)).transpose) := by
          simp only [Matrix.mul_assoc]
      _ = tbM := by
          have h1 : (c : Matrix (Fin 12) (Fin 12) (ZMod 3)).transpose *
              ((c⁻¹ : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)).transpose = 1 := by
            rw [← Matrix.transpose_mul, cm_inv_mul, Matrix.transpose_one]
          rw [cm_inv_mul, h1]; simp
  have key : ∀ u w : Fin 12 → ZMod 3, u ⬝ᵥ (w ᵥ* ((c⁻¹ : GL (Fin 12) (ZMod 3)) :
      Matrix (Fin 12) (Fin 12) (ZMod 3))) = (u ᵥ* ((c⁻¹ : GL (Fin 12) (ZMod 3)) :
      Matrix (Fin 12) (Fin 12) (ZMod 3)).transpose) ⬝ᵥ w := by
    intro u w
    have := Matrix.dotProduct_mulVec u (((c⁻¹ : GL (Fin 12) (ZMod 3)) :
      Matrix (Fin 12) (Fin 12) (ZMod 3)).transpose) w
    rw [Matrix.mulVec_transpose] at this
    exact this
  unfold cubeQ
  rw [vm_conj, key, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, ← Matrix.mul_assoc, hM']

/-- Forward invariance of the hypotheses. -/
theorem pairHyp_conj {A D : GL (Fin 12) (ZMod 3)} {e : ℕ} {b3 b2 : Fin 12 → ZMod 3}
    (hc : c ∈ rhoH0.range) (h : PairHyp A D e b3 b2) :
    PairHyp (c * A * c⁻¹) (c * D * c⁻¹) e
      (b3 ᵥ* ((c⁻¹ : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)))
      (b2 ᵥ* ((c⁻¹ : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3))) := by
  obtain ⟨hA, hD, hAD, hA3, hr, hDe, hres, h3, h2, hcc⟩ := h
  refine ⟨mul_mem (mul_mem hc hA) (inv_mem hc), mul_mem (mul_mem hc hD) (inv_mem hc), ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · calc c * A * c⁻¹ * (c * D * c⁻¹) = c * (A * D) * c⁻¹ := by group
      _ = c * (D * A) * c⁻¹ := by rw [hAD]
      _ = _ := by group
  · rw [conj_pow, hA3]; group
  · have e1 : c * A * c⁻¹ = c⁻¹⁻¹ * A * c⁻¹ := by rw [inv_inv]
    rw [e1, rank_sq_conj]; exact hr
  · rw [conj_pow, hDe]; group
  · rcases hres with h | h
    · left; rw [h]; group
    · right; rw [conj_pow, mfix_conj]; exact h
  · have e : (1 + ((c * A * c⁻¹ : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) +
        ((c * A * c⁻¹ : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) ^ 2) =
        (c : Matrix (Fin 12) (Fin 12) (ZMod 3)) *
          (1 + (A : Matrix (Fin 12) (Fin 12) (ZMod 3)) +
            (A : Matrix (Fin 12) (Fin 12) (ZMod 3)) ^ 2) *
          ((c⁻¹ : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) := by
      rw [conj_pow_mat c A 2, cm_conj]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, cm_mul_inv]
    rw [e, vm_conj, h3, Matrix.zero_vecMul]
  · have e : ∑ i ∈ Finset.range (2 ^ e),
        ((c * D * c⁻¹ : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) ^ i =
        (c : Matrix (Fin 12) (Fin 12) (ZMod 3)) *
          (∑ i ∈ Finset.range (2 ^ e), (D : Matrix (Fin 12) (Fin 12) (ZMod 3)) ^ i) *
          ((c⁻¹ : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl (fun i _ => conj_pow_mat c D i)
    rw [e, vm_conj, h2, Matrix.zero_vecMul]
  · rw [cm_conj c D, cm_conj c A, vm_conj, vm_conj, ← Matrix.add_vecMul, ← Matrix.add_vecMul, hcc]

/-- **Conjugation invariance of the hypotheses** of `pair_cover_data`. -/
theorem pairCover_conj {A D : GL (Fin 12) (ZMod 3)} {e : ℕ} {b3 b2 : Fin 12 → ZMod 3}
    (hc : c ∈ rhoH0.range) :
    PairHyp A D e b3 b2 ↔
    PairHyp (c * A * c⁻¹) (c * D * c⁻¹) e
      (b3 ᵥ* ((c⁻¹ : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)))
      (b2 ᵥ* ((c⁻¹ : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3))) := by
  refine ⟨pairHyp_conj c hc, fun h => ?_⟩
  have key := pairHyp_conj c⁻¹ (inv_mem hc) h
  have e1 : ∀ X : GL (Fin 12) (ZMod 3), c⁻¹ * (c * X * c⁻¹) * c⁻¹⁻¹ = X := fun X => by group
  have e2 : ∀ b : Fin 12 → ZMod 3, (b ᵥ* ((c⁻¹ : GL (Fin 12) (ZMod 3)) :
      Matrix (Fin 12) (Fin 12) (ZMod 3))) ᵥ* (((c⁻¹)⁻¹ : GL (Fin 12) (ZMod 3)) :
      Matrix (Fin 12) (Fin 12) (ZMod 3)) = b := fun b => by
    rw [inv_inv, Matrix.vecMul_vecMul, cm_inv_mul, Matrix.vecMul_one]
  rwa [e1, e1, e2, e2] at key

/-- Forward invariance of the conclusion. -/
theorem pairConcl_fwd {A D : GL (Fin 12) (ZMod 3)} {b3 b2 : Fin 12 → ZMod 3}
    (hc : c ∈ rhoH0.range) (h : PairConcl A D b3 b2) :
    PairConcl (c * A * c⁻¹) (c * D * c⁻¹)
      (b3 ᵥ* ((c⁻¹ : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)))
      (b2 ᵥ* ((c⁻¹ : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3))) := by
  rcases h with ⟨T, hT, hTT, hT1, hmf, hcomm, v, hv1, hv2⟩ | ⟨hN, hq⟩
  · left
    have hAD : c * A * c⁻¹ * (c * D * c⁻¹) = c * (A * D) * c⁻¹ := by group
    refine ⟨c * T * c⁻¹, mul_mem (mul_mem hc hT) (inv_mem hc), ?_, ?_, ?_, ?_,
      v ᵥ* ((c⁻¹ : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)), ?_, ?_⟩
    · rw [show c * T * c⁻¹ * (c * T * c⁻¹) = c * (T * T) * c⁻¹ by group, hTT]; group
    · intro h
      apply hT1
      have : T = c⁻¹ * (c * T * c⁻¹) * c := by group
      rw [this, h]; group
    · rw [mfix_conj]; exact hmf
    · rw [hAD]
      calc _ = c * (T * (A * D)) * c⁻¹ := by group
        _ = c * ((A * D) * T) * c⁻¹ := by rw [hcomm]
        _ = _ := by group
    · have e : ((c * T * c⁻¹ : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) + 1 =
          (c : Matrix (Fin 12) (Fin 12) (ZMod 3)) * ((T : Matrix (Fin 12) (Fin 12) (ZMod 3)) + 1) *
            ((c⁻¹ : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) := by
        rw [cm_conj]
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, cm_mul_inv]
      rw [e, vm_conj, hv1, Matrix.zero_vecMul]
    · have e : ∀ X : GL (Fin 12) (ZMod 3),
          ((c * X * c⁻¹ : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1 =
          (c : Matrix (Fin 12) (Fin 12) (ZMod 3)) * ((X : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) *
            ((c⁻¹ : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) := fun X => by
        rw [cm_conj]
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, cm_mul_inv]
      rw [hAD, e T, e (A * D), cm_conj c D, vm_conj, ← Matrix.add_vecMul, vm_conj, vm_conj, hv2]
  · right
    constructor
    · have e : ((c * A * c⁻¹ : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1 =
          (c : Matrix (Fin 12) (Fin 12) (ZMod 3)) * ((A : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) *
            ((c⁻¹ : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) := by
        rw [cm_conj]
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, cm_mul_inv]
      rw [e, conj_mul, hN]; simp
    · rw [cm_conj, cubeQ_conj c hc, hq]

/-- **Conjugation invariance of the conclusion** of `pair_cover_data`. -/
theorem pairConcl_iff_conj {A D : GL (Fin 12) (ZMod 3)} {b3 b2 : Fin 12 → ZMod 3}
    (hc : c ∈ rhoH0.range) :
    PairConcl A D b3 b2 ↔
    PairConcl (c * A * c⁻¹) (c * D * c⁻¹)
      (b3 ᵥ* ((c⁻¹ : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)))
      (b2 ᵥ* ((c⁻¹ : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3))) := by
  refine ⟨pairConcl_fwd c hc, fun h => ?_⟩
  have key := pairConcl_fwd c⁻¹ (inv_mem hc) h
  have e1 : ∀ X : GL (Fin 12) (ZMod 3), c⁻¹ * (c * X * c⁻¹) * c⁻¹⁻¹ = X := fun X => by group
  have e2 : ∀ b : Fin 12 → ZMod 3, (b ᵥ* ((c⁻¹ : GL (Fin 12) (ZMod 3)) :
      Matrix (Fin 12) (Fin 12) (ZMod 3))) ᵥ* (((c⁻¹)⁻¹ : GL (Fin 12) (ZMod 3)) :
      Matrix (Fin 12) (Fin 12) (ZMod 3)) = b := fun b => by
    rw [inv_inv, Matrix.vecMul_vecMul, cm_inv_mul, Matrix.vecMul_one]
  rwa [e1, e1, e2, e2] at key

/-- The conclusion pulls back along conjugation (statement posted by). -/
theorem pairConcl_conj {A D : GL (Fin 12) (ZMod 3)} {b3 b2 : Fin 12 → ZMod 3}
    (hc : c ∈ rhoH0.range)
    (h : PairConcl (c * A * c⁻¹) (c * D * c⁻¹)
      (b3 ᵥ* ((c⁻¹ : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)))
      (b2 ᵥ* ((c⁻¹ : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)))) :
    PairConcl A D b3 b2 :=
  (pairConcl_iff_conj c hc).2 h

end Conj

end CFSG.LeanEval.Ore.M
