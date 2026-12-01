module

public import LeanEval.Ore.Lie.POmegaMinus.Base.Stab

/-!
# B3a: stabiliser elements normalise `ρ(SL₂)`, and commute with each other modulo `ρ(SL₂)`.
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus.Base

open Matrix

variable {K : Type} [Field K] [Finite K] (b c : K) [Fact (Irreducible (fp b c))]

/-- the two kinds of stabiliser elements -/
@[expose] noncomputable def Mfun (θ : F b c) (ε : Bool) (X : Matrix (Fin 2) (Fin 2) (F b c)) :
    Matrix (Fin 2) (Fin 2) (F b c) :=
  if ε then Dg b c θ * Xᵀ * ct b c (Dg b c θ) else Dg b c θ * X * ct b c (Dg b c θ)

/-- `h` acts on `Φ`-coordinates through `Mfun θ ε`. -/
@[expose] def IsStabForm (h : Matrix (Idx 1) (Idx 1) K) (θ : F b c) (ε : Bool) : Prop :=
  ∀ v, Phi b c (h *ᵥ v) = Mfun b c θ ε (Phi b c v)

theorem ct_ct' (A : Matrix (Fin 2) (Fin 2) (F b c)) : ct b c (ct b c A) = A := ct_ct b c A

theorem ct_map_transpose (A : Matrix (Fin 2) (Fin 2) (F b c)) :
    (ct b c A)ᵀ = A.map (sg b c) := by
  unfold ct; simp

theorem ct_map (A : Matrix (Fin 2) (Fin 2) (F b c)) :
    ct b c (A.map (sg b c)) = Aᵀ := by
  unfold ct; ext i j; simp [sg_sg]

theorem Dg_mul_inv {θ : F b c} (hθ : θ ≠ 0) : Dg b c θ⁻¹ * Dg b c θ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Dg, Matrix.mul_apply, Fin.sum_univ_two, hθ]

theorem Dg_inv_mul {θ : F b c} (hθ : θ ≠ 0) : Dg b c θ * Dg b c θ⁻¹ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Dg, Matrix.mul_apply, Fin.sum_univ_two, hθ]

theorem ct_one : ct b c (1 : Matrix (Fin 2) (Fin 2) (F b c)) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ct]

theorem ct_Dg_mul {θ : F b c} (hθ : θ ≠ 0) : ct b c (Dg b c θ) * ct b c (Dg b c θ⁻¹) = 1 := by
  rw [← ct_mul, Dg_mul_inv b c hθ, ct_one]

theorem det_Dg (θ : F b c) : (Dg b c θ).det = θ := by simp [Dg, det_fin_two]

theorem normalize (h : Matrix (Idx 1) (Idx 1) K) (θ : F b c) (ε : Bool) (hθ : θ ≠ 0)
    (hform : IsStabForm b c h θ ε) (A : SpecialLinearGroup (Fin 2) (F b c)) :
    ∃ A' : SpecialLinearGroup (Fin 2) (F b c), ∀ v,
      h *ᵥ ((rho b c A : Matrix.GeneralLinearGroup (Idx 1) K) *ᵥ v) =
        ((rho b c A' : Matrix.GeneralLinearGroup (Idx 1) K) : Matrix (Idx 1) (Idx 1) K) *ᵥ (h *ᵥ v) := by
  have hA : (A : Matrix (Fin 2) (Fin 2) (F b c)).det = 1 := A.2
  have hE := Dg_mul_inv b c hθ
  have hE' := ct_Dg_mul b c hθ
  have hθ' : θ⁻¹ ≠ 0 := inv_ne_zero hθ
  cases ε
  · have hd : (Dg b c θ * (A : Matrix (Fin 2) (Fin 2) (F b c)) * Dg b c θ⁻¹).det = 1 := by
      rw [det_mul, det_mul, det_Dg, det_Dg, hA]; field_simp
    let A' : SpecialLinearGroup (Fin 2) (F b c) := ⟨_, hd⟩
    have hA' : (A' : Matrix (Fin 2) (Fin 2) (F b c)) = Dg b c θ * (A : Matrix (Fin 2) (Fin 2) (F b c)) * Dg b c θ⁻¹ := rfl
    refine ⟨A', fun v => ?_⟩
    apply Phi_inj b c
    rw [hform, rho_mulVec, rho_mulVec, act_spec, act_spec, hform, hA']
    simp only [Mfun, Bool.false_eq_true, if_false, ct_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Dg b c θ⁻¹) (Dg b c θ), hE, Matrix.one_mul,
      ← Matrix.mul_assoc (ct b c (Dg b c θ)) (ct b c (Dg b c θ⁻¹)), hE', Matrix.one_mul]
  · have hd : (Dg b c θ * (A : Matrix (Fin 2) (Fin 2) (F b c)).map (sg b c) * Dg b c θ⁻¹).det = 1 := by
      have e := RingHom.map_det (sg b c : F b c →+* F b c) (A : Matrix (Fin 2) (Fin 2) (F b c))
      rw [hA, map_one] at e
      have e2 : ((A : Matrix (Fin 2) (Fin 2) (F b c)).map (sg b c)).det = 1 := e.symm
      rw [det_mul, det_mul, det_Dg, det_Dg, e2]; field_simp
    let A' : SpecialLinearGroup (Fin 2) (F b c) := ⟨_, hd⟩
    have hA' : (A' : Matrix (Fin 2) (Fin 2) (F b c)) = Dg b c θ * (A : Matrix (Fin 2) (Fin 2) (F b c)).map (sg b c) * Dg b c θ⁻¹ := rfl
    refine ⟨A', fun v => ?_⟩
    apply Phi_inj b c
    rw [hform, rho_mulVec, rho_mulVec, act_spec, act_spec, hform, hA']
    simp only [Mfun, if_true, ct_mul, Matrix.transpose_mul, ct_map_transpose, ct_map]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Dg b c θ⁻¹) (Dg b c θ), hE, Matrix.one_mul,
      ← Matrix.mul_assoc (ct b c (Dg b c θ)) (ct b c (Dg b c θ⁻¹)), hE', Matrix.one_mul]

@[expose] noncomputable def CM (α : F b c) : Matrix (Fin 2) (Fin 2) (F b c) := !![α, 0; 0, α⁻¹]

theorem det_CM {α : F b c} (hα : α ≠ 0) : (CM b c α).det = 1 := by
  simp [CM, det_fin_two, hα]

theorem sg_inv_of_norm {θ : F b c} (h : θ * sg b c θ = 1) : sg b c θ = θ⁻¹ := by
  have hθ : θ ≠ 0 := by rintro rfl; simp at h
  field_simp; linear_combination h

theorem Mfun_false (θ : F b c) (X : Matrix (Fin 2) (Fin 2) (F b c)) :
    Mfun b c θ false X = !![θ * sg b c θ * X 0 0, θ * X 0 1; sg b c θ * X 1 0, X 1 1] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Mfun, Dg, ct, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] <;> ring

theorem Mfun_true (θ : F b c) (X : Matrix (Fin 2) (Fin 2) (F b c)) :
    Mfun b c θ true X = !![θ * sg b c θ * X 0 0, θ * X 1 0; sg b c θ * X 0 1, X 1 1] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Mfun, Dg, ct, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] <;> ring

theorem CM_conj (α : F b c) (Y : Matrix (Fin 2) (Fin 2) (F b c)) :
    CM b c α * Y * ct b c (CM b c α) =
      !![α * sg b c α * Y 0 0, α * sg b c α⁻¹ * Y 0 1; α⁻¹ * sg b c α * Y 1 0, α⁻¹ * sg b c α⁻¹ * Y 1 1] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [CM, ct, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] <;> ring

theorem comm_identity (θ θ' : F b c) (hθ : θ * sg b c θ = 1) (hθ' : θ' * sg b c θ' = 1)
    (ε ε' : Bool) :
    ∃ α : F b c, α ≠ 0 ∧ ∀ X : Matrix (Fin 2) (Fin 2) (F b c), Mfun b c θ ε (Mfun b c θ' ε' X) =
      CM b c α * Mfun b c θ' ε' (Mfun b c θ ε X) * ct b c (CM b c α) := by
  have h0 : θ ≠ 0 := by rintro rfl; simp at hθ
  have h0' : θ' ≠ 0 := by rintro rfl; simp at hθ'
  have s1 := sg_inv_of_norm b c hθ
  have s2 := sg_inv_of_norm b c hθ'
  cases ε <;> cases ε'
  · refine ⟨1, one_ne_zero, fun X => ?_⟩
    simp only [Mfun_false, Mfun_true, CM_conj]
    ext i j; fin_cases i <;> fin_cases j <;> simp [s1, s2] <;> field_simp <;> simp
  · refine ⟨θ, h0, fun X => ?_⟩
    simp only [Mfun_false, Mfun_true, CM_conj]
    ext i j; fin_cases i <;> fin_cases j <;> simp [s1, s2] <;> field_simp <;> simp
  · refine ⟨θ'⁻¹, inv_ne_zero h0', fun X => ?_⟩
    simp only [Mfun_false, Mfun_true, CM_conj]
    ext i j; fin_cases i <;> fin_cases j <;> simp [s1, s2] <;> field_simp <;> simp
  · refine ⟨θ * θ'⁻¹, mul_ne_zero h0 (inv_ne_zero h0'), fun X => ?_⟩
    simp only [Mfun_false, Mfun_true, CM_conj]
    ext i j; fin_cases i <;> fin_cases j <;> simp [s1, s2] <;> field_simp <;> simp

end CFSG.LeanEval.Ore.OmegaMinus.Base
