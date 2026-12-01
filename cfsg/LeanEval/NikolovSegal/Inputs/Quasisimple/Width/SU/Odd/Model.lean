module

public import LeanEval.NikolovSegal.Inputs.Quasisimple.Width.SU.Odd.Blk3

/-!
# The odd unitary group `UHo σ ι` (node `wSU-odd-model`)

`SU_{2m+1}` for the Gram matrix `Jo = [[0,0,1],[0,1,0],[1,0,0]]` on `ι ⊕ Unit ⊕ ι`.
Radical elements: `rho v S = [[1,v,S],[0,1,-v*],[0,0,1]]` (`S + S* + v v* = 0`),
`lam y T = [[1,0,0],[y,1,0],[T,-y*,1]]` (`T + T* + y* y = 0`), Levi `levi a = diag(a, σ(det a)/det
a, a*⁻¹)`.
-/

public section

namespace NikolovSegal.Quasisimple.Width.SU

open Matrix CFSG.ClassicalGroups.Unitary

variable {F : Type*} [Field F] (σ : F ≃+* F) {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Gram matrix. -/
@[expose] def Jo : Matrix (ι ⊕ Unit ⊕ ι) (ι ⊕ Unit ⊕ ι) F := blk3 0 0 1 0 1 0 1 0 0

/-- Odd-dimensional `SU` of the Gram matrix `Jo`. -/
@[expose] def UHo (ι : Type*) [Fintype ι] [DecidableEq ι] : Subgroup (GL (ι ⊕ Unit ⊕ ι) F) where
  carrier := {g | cj σ (g : Matrix (ι ⊕ Unit ⊕ ι) (ι ⊕ Unit ⊕ ι) F) * Jo *
      (g : Matrix (ι ⊕ Unit ⊕ ι) (ι ⊕ Unit ⊕ ι) F) = Jo ∧
    (g : Matrix (ι ⊕ Unit ⊕ ι) (ι ⊕ Unit ⊕ ι) F).det = 1}
  mul_mem' {A B} hA hB := by
    refine ⟨?_, by rw [Units.val_mul, det_mul, hA.2, hB.2, one_mul]⟩
    have e : cj σ ((A : Matrix (ι ⊕ Unit ⊕ ι) (ι ⊕ Unit ⊕ ι) F) *
      (B : Matrix (ι ⊕ Unit ⊕ ι) (ι ⊕ Unit ⊕ ι) F)) * Jo *
        ((A : Matrix (ι ⊕ Unit ⊕ ι) (ι ⊕ Unit ⊕ ι) F) *
          (B : Matrix (ι ⊕ Unit ⊕ ι) (ι ⊕ Unit ⊕ ι) F)) =
        cj σ (B : Matrix (ι ⊕ Unit ⊕ ι) (ι ⊕ Unit ⊕ ι) F) *
          (cj σ (A : Matrix (ι ⊕ Unit ⊕ ι) (ι ⊕ Unit ⊕ ι) F) * Jo *
            (A : Matrix (ι ⊕ Unit ⊕ ι) (ι ⊕ Unit ⊕ ι) F)) *
            (B : Matrix (ι ⊕ Unit ⊕ ι) (ι ⊕ Unit ⊕ ι) F) := by
      rw [cj_mul]
      simp only [Matrix.mul_assoc]
    rw [Units.val_mul, e, hA.1, hB.1]
  one_mem' := ⟨by simp [cj_one], by simp⟩
  inv_mem' {A} hA := by
    have hAB : (A : Matrix (ι ⊕ Unit ⊕ ι) (ι ⊕ Unit ⊕ ι) F) *
        ((A⁻¹ : GL (ι ⊕ Unit ⊕ ι) F) : Matrix _ _ F) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    refine ⟨?_, ?_⟩
    · have key : cj σ ((A⁻¹ : GL (ι ⊕ Unit ⊕ ι) F) : Matrix _ _ F) *
          (cj σ (A : Matrix (ι ⊕ Unit ⊕ ι) (ι ⊕ Unit ⊕ ι) F) * Jo * (A : Matrix _ _ F)) *
            ((A⁻¹ : GL (ι ⊕ Unit ⊕ ι) F) : Matrix _ _ F) =
          cj σ ((A : Matrix _ _ F) * ((A⁻¹ : GL (ι ⊕ Unit ⊕ ι) F) : Matrix _ _ F)) * Jo *
            ((A : Matrix _ _ F) * ((A⁻¹ : GL (ι ⊕ Unit ⊕ ι) F) : Matrix _ _ F)) := by
        rw [cj_mul]
        simp only [Matrix.mul_assoc]
      rw [hA.1, hAB, cj_one, Matrix.one_mul, Matrix.mul_one] at key
      exact key
    · have := congrArg Matrix.det hAB
      rw [det_mul, det_one, hA.2, one_mul] at this
      exact this

/-- The underlying matrix. -/
@[expose] def UHo.mat {σ : F ≃+* F} (g : UHo σ ι) : Matrix (ι ⊕ Unit ⊕ ι) (ι ⊕ Unit ⊕ ι) F :=
  ((g : GL (ι ⊕ Unit ⊕ ι) F) : Matrix _ _ F)

theorem UHo.ext_mat {σ : F ≃+* F} {g h : UHo σ ι} (e : UHo.mat g = UHo.mat h) : g = h :=
  Subtype.ext (Units.ext e)

theorem UHo.mat_mul {σ : F ≃+* F} (g h : UHo σ ι) : UHo.mat (g * h) = UHo.mat g * UHo.mat h := rfl

theorem UHo.mat_one {σ : F ≃+* F} : UHo.mat (1 : UHo σ ι) = 1 := rfl

theorem UHo.cj_J_mul {σ : F ≃+* F} (g : UHo σ ι) : cj σ (UHo.mat g) * Jo * UHo.mat g = Jo := g.2.1

theorem UHo.det_mat {σ : F ≃+* F} (g : UHo σ ι) : (UHo.mat g).det = 1 := g.2.2

/-- Build an element of `UHo` from a matrix. -/
@[expose] noncomputable def mkUHo (M : Matrix (ι ⊕ Unit ⊕ ι) (ι ⊕ Unit ⊕ ι) F)
    (h1 : cj σ M * Jo * M = Jo) (h2 : M.det = 1) : UHo σ ι :=
  ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero M (by rw [h2]; exact one_ne_zero), h1, h2⟩

theorem mkUHo_mat (M : Matrix (ι ⊕ Unit ⊕ ι) (ι ⊕ Unit ⊕ ι) F) (h1 : cj σ M * Jo * M = Jo)
    (h2 : M.det = 1) : UHo.mat (mkUHo σ M h1 h2) = M := rfl

/-- Elements of the upper radical. -/
@[expose] noncomputable def rho (hσ : IsUnitaryInvolution σ) (v : ι → F) (S : Matrix ι ι F)
    (h : S + cj σ S + vecMulVec v (fun i => σ (v i)) = 0) : UHo σ ι :=
  mkUHo σ (blk3 1 v S 0 1 (fun i => - σ (v i)) 0 0 1)
    (by
      rw [cj_blk3, Jo, blk3_mul, blk3_mul]
      congr 1
      all_goals simp [cj_one, cj_zero, hσ.invol]
      all_goals first | rfl | (left; rfl) | skip
      all_goals first
        | (ext x; simp [Matrix.vecMul, dotProduct]; done)
        | (ext x y; have := congrFun (congrFun h x) y
           simp [vecMulVec_apply] at this ⊢; linear_combination this))
    (by
      rw [det_blk3_upper]
      simp)

/-- Elements of the lower radical. -/
@[expose] noncomputable def lam (hσ : IsUnitaryInvolution σ) (y : ι → F) (T : Matrix ι ι F)
    (h : T + cj σ T + vecMulVec (fun i => σ (y i)) y = 0) : UHo σ ι :=
  mkUHo σ (blk3 1 0 0 y 1 0 T (fun i => - σ (y i)) 1)
    (by
      rw [cj_blk3, Jo, blk3_mul, blk3_mul]
      congr 1
      all_goals simp [cj_one, cj_zero, hσ.invol]
      all_goals first | rfl | (left; rfl) | skip
      all_goals first
        | (ext x; simp [Matrix.vecMul, dotProduct]; done)
        | (ext x y; have := congrFun (congrFun h x) y
           simp [vecMulVec_apply] at this ⊢; linear_combination this))
    (by
      rw [det_blk3_lower]
      simp)

/-- `σ(det a) / det a`. -/
@[expose] noncomputable def dOf (σ : F ≃+* F) (a : GL ι F) : F :=
  σ (a : Matrix ι ι F).det / (a : Matrix ι ι F).det

/-- The Levi element `diag(a, σ(det a)/det a, a*⁻¹)`. -/
@[expose] noncomputable def leviOMat (σ : F ≃+* F) (a : GL ι F) :
    Matrix (ι ⊕ Unit ⊕ ι) (ι ⊕ Unit ⊕ ι) F :=
  blk3 (a : Matrix ι ι F) 0 0 0 (dOf σ a) 0 0 0 (cj σ ((a⁻¹ : GL ι F) : Matrix ι ι F))

theorem det_ne_zero_gl (a : GL ι F) : (a : Matrix ι ι F).det ≠ 0 := by
  intro h0
  exact ((Matrix.isUnit_iff_isUnit_det _).1 a.isUnit).ne_zero h0

theorem dOf_norm (hσ : IsUnitaryInvolution σ) (a : GL ι F) : σ (dOf σ a) * dOf σ a = 1 := by
  have h0 := det_ne_zero_gl a
  have h1 : σ (a : Matrix ι ι F).det ≠ 0 := (map_ne_zero σ).2 h0
  simp only [dOf, map_div₀, hσ.invol]
  field_simp

theorem levi_unitary_aux (hσ : IsUnitaryInvolution σ) (a Ai : Matrix ι ι F) (d : F)
    (h1 : Ai * a = 1) (h2 : cj σ a * cj σ Ai = 1) (hd : σ d * d = 1) :
    cj σ (blk3 a 0 0 0 d 0 0 0 (cj σ Ai)) * Jo * blk3 a 0 0 0 d 0 0 0 (cj σ Ai) = Jo := by
  rw [cj_blk3, Jo, blk3_mul, blk3_mul]
  congr 1
  all_goals simp [cj_one, cj_zero, cj_cj hσ.invol, h1, h2, hd]
  all_goals first
    | rfl
    | (left; rfl)
    | (right; rfl)
    | (ext x; simp [Matrix.vecMul, dotProduct]; done)
    | skip

/-- `diag(a, σ(det a)/det a, (a*)⁻¹)`. -/
@[expose] noncomputable def leviO (hσ : IsUnitaryInvolution σ) (a : GL ι F) : UHo σ ι :=
  mkUHo σ (leviOMat σ a)
    (by
      have h1 : ((a⁻¹ : GL ι F) : Matrix ι ι F) * (a : Matrix ι ι F) = 1 := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      have h2 : cj σ (a : Matrix ι ι F) * cj σ ((a⁻¹ : GL ι F) : Matrix ι ι F) = 1 := by
        rw [← cj_mul, h1, cj_one]
      exact levi_unitary_aux σ hσ _ _ _ h1 h2 (dOf_norm σ hσ a))
    (by
      have h1 : ((a : Matrix ι ι F)).det * (((a⁻¹ : GL ι F) : Matrix ι ι F)).det = 1 := by
        rw [← det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, det_one]
      have hne := det_ne_zero_gl a
      rw [leviOMat, det_blk3_upper, det_cj]
      have : ((a⁻¹ : GL ι F) : Matrix ι ι F).det = ((a : Matrix ι ι F).det)⁻¹ :=
        eq_inv_of_mul_eq_one_right h1
      rw [this, map_inv₀, dOf]
      have h2 : σ (a : Matrix ι ι F).det ≠ 0 := (map_ne_zero σ).2 hne
      field_simp)

end NikolovSegal.Quasisimple.Width.SU
