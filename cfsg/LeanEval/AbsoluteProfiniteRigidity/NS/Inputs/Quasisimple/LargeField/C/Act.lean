module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.C.Basic
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.A.Basic

/-!
# Node `lf-C2`: action of standard automorphisms on `u`, `l`, `d`
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.C

open Matrix CFSG.Open NikolovSegal.Quasisimple.Width.Sp
open CFSG.LocalAnalysis.ComponentInitial.SymplecticHigher

variable {n : ℕ} {K : Type} [Field K]

theorem sp_mat_fieldSp (σ : K ≃+* K) (g : StatedSp n K) :
    mat (fieldSp n K σ g) = (mat g).map σ := rfl

theorem sp_mat_conjSp_dMu (μ : Kˣ) (g : StatedSp n K) :
    mat (conjSp n K (dMu n K μ) g) =
      dmMat n K μ * mat g * dmMat n K ((μ⁻¹ : Kˣ) : K) := rfl

theorem sp_mat_spStd (μ : Kˣ) (σ : K ≃+* K) (g : StatedSp n K) :
    mat (spStd n K μ σ g) =
      dmMat n K μ * (mat g).map σ * dmMat n K ((μ⁻¹ : Kˣ) : K) :=
  rfl

theorem sp_spStd_uSp (μ : Kˣ) (σ : K ≃+* K) (T : Matrix (Fin n) (Fin n) K) (h : Tᵀ = T) :
    spStd n K μ σ (uSp T h) = uSp (((μ⁻¹ : Kˣ) : K) • T.map σ)
      (by rw [transpose_smul, ← transpose_map, h]) := by
  apply mat_injective
  rw [sp_mat_spStd, mat_uSp, mat_uSp]
  have : (fromBlocks (1 : Matrix (Fin n) (Fin n) K) T 0 (1 : Matrix (Fin n) (Fin n) K)).map σ =
      fromBlocks (1 : Matrix (Fin n) (Fin n) K) (T.map σ) 0 (1 : Matrix (Fin n) (Fin n) K) := by
    rw [fromBlocks_map]; simp
  rw [this]
  simp [dmMat, fromBlocks_multiply]

theorem sp_spStd_lSp (μ : Kˣ) (σ : K ≃+* K) (T : Matrix (Fin n) (Fin n) K) (h : Tᵀ = T) :
    spStd n K μ σ (lSp T h) = lSp ((μ : K) • T.map σ)
      (by rw [transpose_smul, ← transpose_map, h]) := by
  apply mat_injective
  rw [sp_mat_spStd, mat_lSp, mat_lSp]
  have : (fromBlocks (1 : Matrix (Fin n) (Fin n) K) 0 T (1 : Matrix (Fin n) (Fin n) K)).map σ =
      fromBlocks (1 : Matrix (Fin n) (Fin n) K) 0 (T.map σ) (1 : Matrix (Fin n) (Fin n) K) := by
    rw [fromBlocks_map]; simp
  rw [this]
  simp [dmMat, fromBlocks_multiply]

theorem sp_inv_map (σ : K ≃+* K) (b b' : GL (Fin n) K)
    (h : (b' : Matrix (Fin n) (Fin n) K) = (b : Matrix (Fin n) (Fin n) K).map σ) :
    ((b'⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      ((b⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map σ := by
  have h1 : (b' : Matrix (Fin n) (Fin n) K) *
      ((b⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map σ = 1 := by
    rw [h, ← map_mul_ringEquiv]
    have : (b : Matrix (Fin n) (Fin n) K) * ((b⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = 1 := by
      rw [← Units.val_mul]; simp
    rw [this]; simp
  calc ((b'⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
      = ((b'⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * ((b' : Matrix (Fin n) (Fin n) K) *
        ((b⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map σ) := by rw [h1, Matrix.mul_one]
    _ = _ := by
      rw [← Matrix.mul_assoc, ← Units.val_mul]; simp

/-- The Levi `SL_n` is fixed up to the field automorphism. -/
theorem sp_spStd_leviSL (μ : Kˣ) (σ : K ≃+* K) (a : Matrix.SpecialLinearGroup (Fin n) K) :
    spStd n K μ σ (leviSL n K a) = leviSL n K (A.slFld σ a) := by
  apply mat_injective
  have hb : ((Matrix.SpecialLinearGroup.toGL (A.slFld σ a) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      ((Matrix.SpecialLinearGroup.toGL a : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map σ := by
    ext i j
    exact A.slFld_apply σ a i j
  have hi := sp_inv_map σ _ _ hb
  rw [sp_mat_spStd]
  simp only [leviSL, MonoidHom.comp_apply, mat_dSp]
  rw [hi]
  set b : Matrix (Fin n) (Fin n) K := ((Matrix.SpecialLinearGroup.toGL a : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
  set c : Matrix (Fin n) (Fin n) K := (((Matrix.SpecialLinearGroup.toGL a)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
  have e1 : (fromBlocks b 0 0 cᵀ).map σ = fromBlocks (b.map σ) 0 0 ((cᵀ).map σ) := by
    rw [fromBlocks_map]; simp
  rw [e1, hb, ← transpose_map]
  simp [dmMat, fromBlocks_multiply, smul_smul]

theorem sclGL_val (l : Kˣ) :
    ((sclGL n K l : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = (l : K) • 1 := rfl

theorem sclGL_inv_val (l : Kˣ) :
    (((sclGL n K l)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = ((l⁻¹ : Kˣ) : K) • 1 := by
  have : (sclGL n K l)⁻¹ = sclGL n K l⁻¹ := by
    rw [inv_eq_iff_mul_eq_one]
    apply Units.ext
    simp [sclGL, smul_smul]
  rw [this]; rfl

/-- `d(λ 1)` acts on `u(T)` by `T ↦ λ² T`. -/
theorem sp_conj_scalar_uSp (l : Kˣ) (T : Matrix (Fin n) (Fin n) K) (h : Tᵀ = T) :
    MulAut.conj (dSp (sclGL n K l)) (uSp T h) =
      uSp (((l : K) ^ 2) • T) (by rw [transpose_smul, h]) := by
  rw [MulAut.conj_apply, dSp_mul_uSp, mul_inv_cancel_right]
  congr 1
  rw [sclGL_val]
  simp [smul_smul, pow_two]

theorem sp_conj_scalar_lSp (l : Kˣ) (T : Matrix (Fin n) (Fin n) K) (h : Tᵀ = T) :
    MulAut.conj (dSp (sclGL n K l)) (lSp T h) =
      lSp (((l : K) ^ 2)⁻¹ • T) (by rw [transpose_smul, h]) := by
  rw [MulAut.conj_apply, dSp_mul_lSp, mul_inv_cancel_right]
  congr 1
  rw [sclGL_inv_val]
  simp [smul_smul, pow_two, mul_inv]

end NikolovSegal.Quasisimple.LargeField.C
