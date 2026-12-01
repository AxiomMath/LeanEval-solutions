module

public import Mathlib
public import LeanEval.NikolovSegal.Inputs.Quasisimple.LargeField.U.Odd.Aut
public import LeanEval.NikolovSegal.Inputs.Quasisimple.LargeField.U.Odd.Heis

/-!
# Torus elements and the action of standard automorphisms on the radicals (node `lfUO-std`)
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.UO

open NikolovSegal.Quasisimple.Width.SU CFSG.ClassicalGroups.Unitary
open Matrix hiding J

variable {F : Type*} [Field F] {σ : F ≃+* F} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `diag(λ, λ⁻¹, δ)` -/
@[expose] def dgM (F : Type*) [Field F] (ι : Type*) [Fintype ι] [DecidableEq ι] (lam δ : F) :
    Matrix (XO ι) (XO ι) F :=
  Matrix.diagonal (Sum.elim (Sum.elim (fun _ => lam) (fun _ => lam⁻¹)) (fun _ => δ))

theorem dgM_mul (lam δ lam' δ' : F) :
    dgM F ι lam δ * dgM F ι lam' δ' = dgM F ι (lam * lam') (δ * δ') := by
  simp only [dgM, Matrix.diagonal_mul_diagonal]
  congr 1
  ext a
  rcases a with (a | a) | a <;> simp [mul_inv, mul_comm]

theorem dgM_one : dgM F ι 1 1 = 1 := by
  simp [dgM]

/-- `diag(λ, λ⁻¹, δ)` as an element of `GL` -/
@[expose] noncomputable def dgO (ι : Type*) [Fintype ι] [DecidableEq ι] (lam δ : Fˣ) : GL (XO ι) F
    where
  val := dgM F ι lam δ
  inv := dgM F ι (lam⁻¹ : Fˣ) (δ⁻¹ : Fˣ)
  val_inv := by
    rw [dgM_mul]; simp [← dgM_one]
  inv_val := by
    rw [dgM_mul]; simp [← dgM_one]

theorem dgO_val (lam δ : Fˣ) : ((dgO ι lam δ : GL (XO ι) F) : Matrix (XO ι) (XO ι) F) = dgM F ι lam
    δ := rfl

theorem cj_dgM (lam δ : F) : cj σ (dgM F ι lam δ) = dgM F ι (σ lam) (σ δ) := by
  unfold dgM
  rw [cj_diagonal]
  congr 1
  ext a
  rcases a with (a | a) | a <;> simp [map_inv₀]

theorem isGUO_dgO {lam δ : Fˣ} (hlam : σ lam = lam) (hδ : σ δ * δ = 1) :
    IsGUO σ (dgO ι lam δ : GL (XO ι) F) := by
  unfold IsGUO
  rw [dgO_val, cj_dgM, hlam]
  have hl : (lam : F) ≠ 0 := lam.ne_zero
  ext a b
  rcases a with (a | a) | a <;> rcases b with (b | b) | b <;>
    simp [dgM, GramO, J, Matrix.mul_apply, Fintype.sum_sum_type, fromBlocks, Matrix.of_apply,
      Matrix.one_apply, Matrix.diagonal_apply, hl, hδ]


theorem dgM_uMat (lam δ : F) (hl : lam ≠ 0) (hδ0 : δ ≠ 0) (hlam : σ lam = lam) (hδ : σ δ * δ = 1)
    (φ : F ≃+* F) (hφ : ∀ x, φ (σ x) = σ (φ x)) (v : ι → F) (S : Matrix ι ι F) :
    dgM F ι lam δ * (uMat σ v S).map φ =
      uMat σ (fun i => lam * δ⁻¹ * φ (v i)) (lam ^ 2 • S.map φ) * dgM F ι lam δ := by
  have hσδ : σ δ = δ⁻¹ := by
    field_simp; linear_combination hδ
  ext a b
  rcases a with (a | a) | a <;> rcases b with (b | b) | b <;>
    simp [dgM, uMat, colV, rowV, fromBlocks, Matrix.of_apply, Matrix.diagonal_mul,
        Matrix.mul_diagonal,
      Matrix.one_apply, hl, hδ0, hφ, hσδ, hlam, map_inv₀, map_mul, Matrix.diagonal_apply] <;>
    field_simp


theorem dgM_lMat (lam δ : F) (hl : lam ≠ 0) (hδ0 : δ ≠ 0) (hlam : σ lam = lam) (hδ : σ δ * δ = 1)
    (φ : F ≃+* F) (hφ : ∀ x, φ (σ x) = σ (φ x)) (w : ι → F) (T : Matrix ι ι F) :
    dgM F ι lam δ * (lMat σ w T).map φ =
      lMat σ (fun i => lam⁻¹ * δ⁻¹ * φ (w i)) (lam⁻¹ ^ 2 • T.map φ) * dgM F ι lam δ := by
  have hσδ : σ δ = δ⁻¹ := by
    field_simp; linear_combination hδ
  ext a b
  rcases a with (a | a) | a <;> rcases b with (b | b) | b <;>
    simp [dgM, lMat, colV, rowV, fromBlocks, Matrix.of_apply, Matrix.diagonal_mul,
        Matrix.mul_diagonal,
      Matrix.one_apply, hl, hδ0, hφ, hσδ, hlam, map_inv₀, map_mul, Matrix.diagonal_apply] <;>
    field_simp

/-- standard parameters -/
structure StdParO (σ : F ≃+* F) where
  d : Fˣ
  hd : σ (d : F) * d = 1
  φ : F ≃+* F
  hφ : ∀ x, φ (σ x) = σ (φ x)

/-- the standard automorphism `g ↦ diag(1,1,d) φ(g) diag(1,1,d)⁻¹` -/
@[expose] noncomputable def stdAutO (hσ : ∀ x, σ (σ x) = x) (π : StdParO σ) : MulAut (UO σ ι) :=
  uoAut hσ (dgO ι 1 π.d) (isGUO_dgO (by simp) π.hd) π.φ π.hφ

theorem det_dgM (lam : F) : (dgM F ι lam 1).det = lam ^ Fintype.card ι * (lam⁻¹) ^ Fintype.card ι :=
    by
  simp [dgM, Matrix.det_diagonal, Fintype.prod_sum_type]

/-- the torus element `diag(λ, λ⁻¹, 1)` of `UO` -/
@[expose] noncomputable def dgUO (ι : Type*) [Fintype ι] [DecidableEq ι] (lam : Fˣ)
    (hlam : σ (lam : F) = lam) : UO σ ι :=
  ⟨dgO ι lam 1, isGUO_dgO hlam (by simp), by
    rw [dgO_val, Units.val_one, det_dgM, ← mul_pow, mul_inv_cancel₀ lam.ne_zero, one_pow]⟩


theorem conjStd_mat (hσ : ∀ x, σ (σ x) = x) (lam : Fˣ) (hlam : σ (lam : F) = lam)
    (π : StdParO σ) (y : UO σ ι) :
    UO.mat ((MulAut.conj (dgUO ι lam hlam) * stdAutO hσ π : MulAut (UO σ ι)) y) =
      dgM F ι lam π.d * (UO.mat y).map π.φ * ((dgO ι lam π.d)⁻¹ : GL (XO ι) F).val := by
  have hD : (dgO ι lam π.d : GL (XO ι) F) = dgO ι lam 1 * dgO ι 1 π.d := by
    apply Units.ext
    simp [dgO_val, dgM_mul]
  have h1 : (((MulAut.conj (dgUO ι lam hlam) * stdAutO hσ π : MulAut (UO σ ι)) y) : UO σ ι).1 =
      (dgO ι lam π.d : GL (XO ι) F) * glMapO π.φ (y : GL (XO ι) F) * (dgO ι lam π.d)⁻¹ := by
    rw [hD]
    show (dgO ι lam 1 : GL (XO ι) F) * ((dgO ι 1 π.d : GL (XO ι) F) * glMapO π.φ (y : GL (XO ι) F) *
      (dgO ι 1 π.d)⁻¹) * (dgO ι lam 1)⁻¹ = _
    group
  show ((((MulAut.conj (dgUO ι lam hlam) * stdAutO hσ π : MulAut (UO σ ι)) y) : UO σ ι).1 : Matrix
      (XO ι) (XO ι) F) = _
  rw [h1, Units.val_mul, Units.val_mul, glMapO_val, dgO_val]
  rfl

theorem conj_of_comm {D : GL (XO ι) F} {X Y : Matrix (XO ι) (XO ι) F}
    (h : (D : Matrix (XO ι) (XO ι) F) * X = Y * (D : Matrix (XO ι) (XO ι) F)) :
    (D : Matrix (XO ι) (XO ι) F) * X * (D⁻¹ : GL (XO ι) F).val = Y := by
  rw [h, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

theorem cond_u (hσ : IsUnitaryInvolution σ) (lam : Fˣ) (hlam : σ (lam : F) = lam) (π : StdParO σ)
    (v : ι → F) (S : Matrix ι ι F) (h : S + cj σ S + vvs σ v = 0) :
    ((lam : F) ^ 2 • S.map π.φ) + cj σ ((lam : F) ^ 2 • S.map π.φ) +
      vvs σ (fun i => (lam : F) * (π.d : F)⁻¹ * π.φ (v i)) = 0 := by
  have hσd : σ (π.d : F)⁻¹ = π.d := by
    have : σ (π.d : F) = (π.d : F)⁻¹ := by
      have h0 := π.d.ne_zero
      field_simp; linear_combination π.hd
    rw [map_inv₀, this, inv_inv]
  ext i j
  have := congrArg π.φ (congrFun (congrFun h i) j)
  simp only [Matrix.add_apply, cj_apply, Matrix.zero_apply, map_add, map_zero, map_mul, vvs,
    Matrix.vecMulVec_apply, π.hφ] at this
  simp only [Matrix.add_apply, cj_apply, Matrix.smul_apply, Matrix.map_apply, vvs,
    Matrix.vecMulVec_apply, Matrix.zero_apply, smul_eq_mul, map_mul, map_pow, hlam, map_inv₀, hσd,
    π.hφ]
  have e1 : (π.d : F) ≠ 0 := π.d.ne_zero
  field_simp
  linear_combination (lam : F) ^ 2 * this


theorem cond_l (hσ : IsUnitaryInvolution σ) (lam : Fˣ) (hlam : σ (lam : F) = lam) (π : StdParO σ)
    (w : ι → F) (T : Matrix ι ι F) (h : T + cj σ T + vvs σ w = 0) :
    (((lam : F)⁻¹) ^ 2 • T.map π.φ) + cj σ (((lam : F)⁻¹) ^ 2 • T.map π.φ) +
      vvs σ (fun i => (lam : F)⁻¹ * (π.d : F)⁻¹ * π.φ (w i)) = 0 := by
  have hσd : σ (π.d : F)⁻¹ = π.d := by
    have : σ (π.d : F) = (π.d : F)⁻¹ := by
      have h0 := π.d.ne_zero
      field_simp; linear_combination π.hd
    rw [map_inv₀, this, inv_inv]
  ext i j
  have := congrArg π.φ (congrFun (congrFun h i) j)
  simp only [Matrix.add_apply, cj_apply, Matrix.zero_apply, map_add, map_zero, map_mul, vvs,
    Matrix.vecMulVec_apply, π.hφ] at this
  simp only [Matrix.add_apply, cj_apply, Matrix.smul_apply, Matrix.map_apply, vvs,
    Matrix.vecMulVec_apply, Matrix.zero_apply, smul_eq_mul, map_mul, map_pow, hlam, map_inv₀, hσd,
    π.hφ]
  have e1 : (π.d : F) ≠ 0 := π.d.ne_zero
  have e2 : (lam : F) ≠ 0 := lam.ne_zero
  field_simp
  linear_combination this

theorem conjStd_uU (hσ : IsUnitaryInvolution σ) (lam : Fˣ) (hlam : σ (lam : F) = lam)
    (π : StdParO σ) (v : ι → F) (S : Matrix ι ι F) (h : S + cj σ S + vvs σ v = 0) :
    (MulAut.conj (dgUO ι lam hlam) * stdAutO hσ.invol π : MulAut (UO σ ι)) (uU hσ.invol v S h) =
      uU hσ.invol (fun i => (lam : F) * (π.d : F)⁻¹ * π.φ (v i)) ((lam : F) ^ 2 • S.map π.φ)
        (cond_u hσ lam hlam π v S h) := by
  apply UO.ext_mat
  rw [conjStd_mat, uU_mat, uU_mat]
  exact conj_of_comm (D := dgO ι lam π.d) (dgM_uMat _ _ lam.ne_zero π.d.ne_zero hlam π.hd π.φ π.hφ v
      S)

theorem conjStd_lU (hσ : IsUnitaryInvolution σ) (lam : Fˣ) (hlam : σ (lam : F) = lam)
    (π : StdParO σ) (w : ι → F) (T : Matrix ι ι F) (h : T + cj σ T + vvs σ w = 0) :
    (MulAut.conj (dgUO ι lam hlam) * stdAutO hσ.invol π : MulAut (UO σ ι)) (lU hσ.invol w T h) =
      lU hσ.invol (fun i => (lam : F)⁻¹ * (π.d : F)⁻¹ * π.φ (w i)) (((lam : F)⁻¹) ^ 2 • T.map π.φ)
        (cond_l hσ lam hlam π w T h) := by
  apply UO.ext_mat
  rw [conjStd_mat, lU_mat, lU_mat]
  exact conj_of_comm (D := dgO ι lam π.d) (dgM_lMat _ _ lam.ne_zero π.d.ne_zero hlam π.hd π.φ π.hφ w
      T)

end NikolovSegal.Quasisimple.LargeField.UO
