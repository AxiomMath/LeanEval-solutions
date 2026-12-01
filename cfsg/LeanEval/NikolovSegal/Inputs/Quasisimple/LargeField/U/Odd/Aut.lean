module

public import Mathlib
public import LeanEval.NikolovSegal.Inputs.Quasisimple.LargeField.U.Odd.Embed
public import LeanEval.NikolovSegal.Inputs.Quasisimple.LargeField.U.Std

/-!
# Standard automorphisms of `UO σ ι` (node `lfUO-aut`)

`uoAut M φ : g ↦ M φ(g) M⁻¹` for `M ∈ GU(diag(J,1))` and `φ` a field automorphism commuting
with `σ`.
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.UO

open NikolovSegal.Quasisimple.Width.SU CFSG.ClassicalGroups.Unitary
open Matrix hiding J
open NikolovSegal.Quasisimple.LargeField.U (cj_map)

variable {F : Type*} [Field F] {σ : F ≃+* F} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `M ∈ GL` with `M* G M = G`. -/
@[expose] def IsGUO (σ : F ≃+* F) (M : GL (XO ι) F) : Prop :=
  cj σ (M : Matrix (XO ι) (XO ι) F) * GramO F ι * (M : Matrix (XO ι) (XO ι) F) = GramO F ι

/-- Entrywise field automorphism on `GL (XO ι)`. -/
@[expose] noncomputable def glMapO (φ : F ≃+* F) : GL (XO ι) F →* GL (XO ι) F :=
  Matrix.GeneralLinearGroup.map (φ : F →+* F)

theorem glMapO_val (φ : F ≃+* F) (g : GL (XO ι) F) :
    ((glMapO φ g : GL (XO ι) F) : Matrix (XO ι) (XO ι) F) = (g : Matrix (XO ι) (XO ι) F).map φ :=
        rfl

theorem GramO_map (φ : F ≃+* F) : (GramO F ι).map φ = GramO F ι := by
  ext a b
  rcases a with (a | a) | a <;> rcases b with (b | b) | b <;>
    simp [GramO, J, fromBlocks, Matrix.one_apply, Matrix.of_apply]

theorem isGUO_inv (hσ : ∀ x, σ (σ x) = x) {M : GL (XO ι) F} (hM : IsGUO σ M) : IsGUO σ M⁻¹ := by
  unfold IsGUO at *
  have h1 : (M : Matrix (XO ι) (XO ι) F) * ((M⁻¹ : GL (XO ι) F) : Matrix (XO ι) (XO ι) F) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have key : cj σ ((M⁻¹ : GL (XO ι) F) : Matrix (XO ι) (XO ι) F) *
      (cj σ (M : Matrix (XO ι) (XO ι) F) * GramO F ι * (M : Matrix (XO ι) (XO ι) F)) *
        ((M⁻¹ : GL (XO ι) F) : Matrix (XO ι) (XO ι) F) =
      cj σ ((M : Matrix (XO ι) (XO ι) F) * ((M⁻¹ : GL (XO ι) F) : Matrix (XO ι) (XO ι) F)) *
        GramO F ι * ((M : Matrix (XO ι) (XO ι) F) * ((M⁻¹ : GL (XO ι) F) : Matrix (XO ι) (XO ι) F))
            := by
    rw [cj_mul]; simp only [Matrix.mul_assoc]
  rw [hM, h1, cj_one, Matrix.one_mul, Matrix.mul_one] at key
  exact key

theorem isGUO_glMap (φ : F ≃+* F) (hφ : ∀ x, φ (σ x) = σ (φ x)) {M : GL (XO ι) F}
    (hM : IsGUO σ M) : IsGUO σ (glMapO φ M) := by
  unfold IsGUO at *
  have := congrArg (fun X : Matrix (XO ι) (XO ι) F => X.map φ) hM
  simp only [Matrix.map_mul, GramO_map] at this
  rw [glMapO_val, cj_map φ hφ]
  exact this

theorem uo_conj_mem (hσ : ∀ x, σ (σ x) = x) {M : GL (XO ι) F} (hM : IsGUO σ M) (φ : F ≃+* F)
    (hφ : ∀ x, φ (σ x) = σ (φ x)) (g : UO σ ι) :
    M * glMapO φ (g : GL (XO ι) F) * M⁻¹ ∈ UO σ ι := by
  have hMi := isGUO_inv hσ hM
  unfold IsGUO at hM hMi
  rw [mem_UO]
  refine ⟨?_, ?_⟩
  · have hg := g.2.1
    have hg' : cj σ (((g : GL (XO ι) F) : Matrix (XO ι) (XO ι) F).map φ) * GramO F ι *
        (((g : GL (XO ι) F) : Matrix (XO ι) (XO ι) F).map φ) = GramO F ι := by
      have := congrArg (fun X : Matrix (XO ι) (XO ι) F => X.map φ) hg
      simp only [Matrix.map_mul, GramO_map] at this
      rw [cj_map φ hφ]
      exact this
    simp only [Units.val_mul, glMapO_val, cj_mul]
    calc _ = cj σ ((M⁻¹ : GL (XO ι) F) : Matrix (XO ι) (XO ι) F) *
          (cj σ (((g : GL (XO ι) F) : Matrix (XO ι) (XO ι) F).map φ) *
              (cj σ (M : Matrix (XO ι) (XO ι) F) *
            GramO F ι * (M : Matrix (XO ι) (XO ι) F)) *
            (((g : GL (XO ι) F) : Matrix (XO ι) (XO ι) F).map φ)) *
          ((M⁻¹ : GL (XO ι) F) : Matrix (XO ι) (XO ι) F) := by
            simp only [Matrix.mul_assoc]
        _ = GramO F ι := by
            rw [hM, hg']
            simpa using hMi
  · have := g.2.2
    simp only [Units.val_mul]
    rw [Matrix.det_mul, Matrix.det_mul, glMapO_val]
    have h1 : ((M : Matrix (XO ι) (XO ι) F)).det * (((M⁻¹ : GL (XO ι) F)) : Matrix (XO ι) (XO ι)
        F).det = 1 := by
      rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
    rw [mul_comm, ← mul_assoc, ← mul_comm ((M : Matrix (XO ι) (XO ι) F).det), h1, one_mul]
    have e : ((((g : GL (XO ι) F) : Matrix (XO ι) (XO ι) F)).map φ).det =
        φ ((((g : GL (XO ι) F) : Matrix (XO ι) (XO ι) F)).det) :=
      (RingHom.map_det (φ : F →+* F) _).symm
    rw [e, this, map_one]

theorem symm_comm' (φ : F ≃+* F) (hφ : ∀ x, φ (σ x) = σ (φ x)) : ∀ x, φ.symm (σ x) = σ (φ.symm x) :=
    by
  intro x
  apply φ.injective
  simp [hφ]

/-- The homomorphism `g ↦ M φ(g) M⁻¹` of `UO`. -/
@[expose] noncomputable def uoHom (hσ : ∀ x, σ (σ x) = x) (M : GL (XO ι) F) (hM : IsGUO σ M)
    (φ : F ≃+* F) (hφ : ∀ x, φ (σ x) = σ (φ x)) : UO σ ι →* UO σ ι where
  toFun g := ⟨M * glMapO φ (g : GL (XO ι) F) * M⁻¹, uo_conj_mem hσ hM φ hφ g⟩
  map_one' := by
    apply Subtype.ext
    simp
  map_mul' g h := by
    apply Subtype.ext
    simp [mul_assoc]

theorem uoHom_val (hσ : ∀ x, σ (σ x) = x) (M : GL (XO ι) F) (hM : IsGUO σ M) (φ : F ≃+* F)
    (hφ : ∀ x, φ (σ x) = σ (φ x)) (g : UO σ ι) :
    ((uoHom hσ M hM φ hφ g : UO σ ι) : GL (XO ι) F) = M * glMapO φ (g : GL (XO ι) F) * M⁻¹ := rfl

theorem glMapO_symm_glMapO (φ : F ≃+* F) (g : GL (XO ι) F) : glMapO φ.symm (glMapO φ g) = g := by
  apply Units.ext
  ext i j
  simp [glMapO_val]

theorem glMapO_glMapO_symm (φ : F ≃+* F) (g : GL (XO ι) F) : glMapO φ (glMapO φ.symm g) = g := by
  apply Units.ext
  ext i j
  simp [glMapO_val]

/-- The automorphism `g ↦ M φ(g) M⁻¹` of `UO`. -/
@[expose] noncomputable def uoAut (hσ : ∀ x, σ (σ x) = x) (M : GL (XO ι) F) (hM : IsGUO σ M)
    (φ : F ≃+* F) (hφ : ∀ x, φ (σ x) = σ (φ x)) : MulAut (UO σ ι) :=
  MulEquiv.mk' ⟨uoHom hσ M hM φ hφ,
    uoHom hσ (glMapO φ.symm M⁻¹) (isGUO_glMap φ.symm (symm_comm' φ hφ) (isGUO_inv hσ hM)) φ.symm
      (symm_comm' φ hφ), fun g => by
        apply Subtype.ext
        simp only [uoHom_val, map_mul, map_inv, glMapO_symm_glMapO, inv_inv]
        group, fun g => by
        apply Subtype.ext
        simp only [uoHom_val, map_mul, map_inv, glMapO_glMapO_symm, inv_inv]
        group⟩ (uoHom hσ M hM φ hφ).map_mul

theorem uoAut_val (hσ : ∀ x, σ (σ x) = x) (M : GL (XO ι) F) (hM : IsGUO σ M) (φ : F ≃+* F)
    (hφ : ∀ x, φ (σ x) = σ (φ x)) (g : UO σ ι) :
    ((uoAut hσ M hM φ hφ g : UO σ ι) : GL (XO ι) F) = M * glMapO φ (g : GL (XO ι) F) * M⁻¹ := rfl

end NikolovSegal.Quasisimple.LargeField.UO
