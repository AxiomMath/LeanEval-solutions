module

public import Mathlib
public import LeanEval.NikolovSegal.Inputs.Quasisimple.LargeField.U.Torus
public import CFSG.LocalAnalysis.ComponentInitial.LinearHigherAutomorphismData

/-!
# The Levi factor `SL_ι(F) ↪ UH σ ι` and the action of the standard automorphisms on it
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.U

open NikolovSegal.Quasisimple.Width.SU CFSG.ClassicalGroups.Unitary
open Matrix hiding J

variable {F : Type*} [Field F] {σ : F ≃+* F} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `a ↦ diag(a, (a*)⁻¹)` as a homomorphism `GL_ι(F) → GL_{ι⊕ι}(F)`. -/
@[expose] noncomputable def leviGLHom (hσ : ∀ x, σ (σ x) = x) : GL ι F →* GL (ι ⊕ ι) F where
  toFun := leviGL σ
  map_one' := by
    apply Units.ext
    rw [leviGL_val]
    simp [leviMat, cj_one, fromBlocks_one]
  map_mul' a b := by
    apply Units.ext
    rw [Units.val_mul, leviGL_val, leviGL_val, leviGL_val]
    simp only [leviMat, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      _root_.mul_inv_rev, Units.val_mul, cj_mul]

theorem leviGLHom_apply (hσ : ∀ x, σ (σ x) = x) (a : GL ι F) : leviGLHom hσ a = leviGL σ a := rfl

theorem leviGL_det (hσ : ∀ x, σ (σ x) = x) (a : GL ι F)
    (h : ((a : GL ι F) : Matrix ι ι F).det = 1) :
    ((leviGL σ a : GL (ι ⊕ ι) F) : Matrix (ι ⊕ ι) (ι ⊕ ι) F).det = 1 := by
  have h1 : ((a : Matrix ι ι F)).det * (((a⁻¹ : GL ι F)) : Matrix ι ι F).det = 1 := by
    rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
  rw [leviGL_val, leviMat, Matrix.det_fromBlocks_zero₂₁, det_cj, h, one_mul]
  have : ((a⁻¹ : GL ι F) : Matrix ι ι F).det = 1 := by rw [h, one_mul] at h1; exact h1
  rw [this, map_one]

/-- The Levi embedding `SL_ι(F) → UH σ ι`. -/
@[expose] noncomputable def leviH (hσ : ∀ x, σ (σ x) = x) :
    Matrix.SpecialLinearGroup ι F →* UH σ ι where
  toFun a := ⟨leviGL σ (Matrix.SpecialLinearGroup.toGL a), isGU_leviGL hσ _,
    leviGL_det hσ _ (by simp [Matrix.SpecialLinearGroup.toGL])⟩
  map_one' := by
    apply Subtype.ext
    show leviGL σ (Matrix.SpecialLinearGroup.toGL 1) = 1
    rw [map_one]; exact (leviGLHom hσ).map_one
  map_mul' a b := by
    apply Subtype.ext
    show leviGL σ (Matrix.SpecialLinearGroup.toGL (a * b)) =
      leviGL σ (Matrix.SpecialLinearGroup.toGL a) * leviGL σ (Matrix.SpecialLinearGroup.toGL b)
    rw [map_mul]; exact (leviGLHom hσ).map_mul _ _

theorem leviH_val (hσ : ∀ x, σ (σ x) = x) (a : Matrix.SpecialLinearGroup ι F) :
    ((leviH hσ a : UH σ ι) : GL (ι ⊕ ι) F) = leviGL σ (Matrix.SpecialLinearGroup.toGL a) := rfl

theorem glMap_leviGL (φ : F ≃+* F) (hφ : ∀ x, φ (σ x) = σ (φ x)) (a : GL ι F) :
    glMap φ (leviGL σ a) = leviGL σ (Matrix.GeneralLinearGroup.map (φ : F →+* F) a) := by
  apply Units.ext
  rw [glMap_val, leviGL_val, leviGL_val]
  simp only [leviMat, Matrix.fromBlocks_map, Matrix.map_zero _ (map_zero φ)]
  congr 1
  have e : ((Matrix.GeneralLinearGroup.map (φ : F →+* F) a)⁻¹ : GL ι F) =
      Matrix.GeneralLinearGroup.map (φ : F →+* F) a⁻¹ := (map_inv _ a).symm
  rw [e]
  show (cj σ ((a⁻¹ : GL ι F) : Matrix ι ι F)).map φ = cj σ (((a⁻¹ : GL ι F) : Matrix ι ι F).map φ)
  rw [cj_map φ hφ]

open CFSG.ComponentClassification in
theorem stdAut_leviH (hσ : IsUnitaryInvolution σ) {m : ℕ} (u : Fˣ) (φ : F ≃+* F)
    (hφ : ∀ x, φ (σ x) = σ (φ x)) (a : Matrix.SpecialLinearGroup (Fin (m + 1)) F) :
    stdAut hσ.invol (dU u) φ hφ (leviH hσ.invol a) =
      leviH hσ.invol (CatalogueBHigherLinearAction.slConjugation (m + 1) F (dU u)
        (CatalogueBHigherLinearField.slFieldAut (Fin (m + 1)) F φ a)) := by
  apply Subtype.ext
  show (leviGL σ (dU u) * glMap φ (leviGL σ (Matrix.SpecialLinearGroup.toGL a)) *
    (leviGL σ (dU u))⁻¹ : GL _ F) = leviGL σ (Matrix.SpecialLinearGroup.toGL _)
  rw [glMap_leviGL φ hφ, CatalogueBHigherLinearAction.toGL_slConjugation]
  have h1 : Matrix.SpecialLinearGroup.toGL (CatalogueBHigherLinearField.slFieldAut (Fin (m + 1)) F φ
      a) =
      Matrix.GeneralLinearGroup.map (φ : F →+* F) (Matrix.SpecialLinearGroup.toGL a) :=
    CatalogueBHigherLinearField.toGL_slFieldEquiv _ _ _
  rw [h1]
  have h2 : (leviGLHom hσ.invol) (dU u * Matrix.GeneralLinearGroup.map (φ : F →+* F)
      (Matrix.SpecialLinearGroup.toGL a) * (dU u)⁻¹) =
      (leviGLHom hσ.invol) (dU u) * (leviGLHom hσ.invol) (Matrix.GeneralLinearGroup.map
          (φ : F →+* F)
      (Matrix.SpecialLinearGroup.toGL a)) * ((leviGLHom hσ.invol) (dU u))⁻¹ := by
    rw [map_mul, map_mul, map_inv]
  exact h2.symm

end NikolovSegal.Quasisimple.LargeField.U
