module

public import Mathlib
public import LeanEval.NikolovSegal.Inputs.Quasisimple.Width.SU.Model

/-!
# Standard automorphisms of the hyperbolic unitary group `UH σ ι` (node `lfU-std`)

`uhAut M φ`: `g ↦ M · φ(g) · M⁻¹`, `M ∈ GU` (i.e. `M* J M = J`), `φ` a field automorphism
commuting with `σ`.  Standard class: `M = leviMat (diag(u,1,…,1))`.
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.U

open NikolovSegal.Quasisimple.Width.SU CFSG.ClassicalGroups.Unitary
open Matrix hiding J

variable {F : Type*} [Field F] {σ : F ≃+* F} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `M ∈ GL` with `M* J M = J`. -/
@[expose] def IsGU (σ : F ≃+* F) (M : GL (ι ⊕ ι) F) : Prop :=
  cj σ (M : Matrix (ι ⊕ ι) (ι ⊕ ι) F) * NikolovSegal.Quasisimple.Width.SU.J *
      (M : Matrix (ι ⊕ ι) (ι ⊕ ι) F) = NikolovSegal.Quasisimple.Width.SU.J

/-- Entrywise field automorphism on `GL`. -/
@[expose] noncomputable def glMap (φ : F ≃+* F) : GL (ι ⊕ ι) F →* GL (ι ⊕ ι) F :=
  Matrix.GeneralLinearGroup.map (φ : F →+* F)

theorem glMap_val (φ : F ≃+* F) (g : GL (ι ⊕ ι) F) :
    ((glMap φ g : GL (ι ⊕ ι) F) : Matrix (ι ⊕ ι) (ι ⊕ ι) F) =
      (g : Matrix (ι ⊕ ι) (ι ⊕ ι) F).map φ := rfl

theorem cj_map (φ : F ≃+* F) (hφ : ∀ x, φ (σ x) = σ (φ x)) {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n F) : cj σ (A.map φ) = (cj σ A).map φ := by
  ext i j; simp [hφ]

local notation "JJ" => (NikolovSegal.Quasisimple.Width.SU.J : Matrix (ι ⊕ ι) (ι ⊕ ι) F)

theorem J_map (φ : F ≃+* F) : (JJ).map φ = JJ := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [NikolovSegal.Quasisimple.Width.SU.J, Matrix.fromBlocks, Matrix.one_apply, eq_comm]

theorem isGU_inv {M : GL (ι ⊕ ι) F} (hσ : ∀ x, σ (σ x) = x) (hM : IsGU σ M) : IsGU σ M⁻¹ := by
  unfold IsGU at *
  have h1 : (M : Matrix (ι ⊕ ι) (ι ⊕ ι) F) * ((M⁻¹ : GL (ι ⊕ ι) F) : Matrix (ι ⊕ ι) (ι ⊕ ι) F) = 1
      := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have key : cj σ ((M⁻¹ : GL (ι ⊕ ι) F) : Matrix (ι ⊕ ι) (ι ⊕ ι) F) *
      (cj σ (M : Matrix (ι ⊕ ι) (ι ⊕ ι) F) * JJ * (M : Matrix (ι ⊕ ι) (ι ⊕ ι) F)) *
        ((M⁻¹ : GL (ι ⊕ ι) F) : Matrix (ι ⊕ ι) (ι ⊕ ι) F) =
      cj σ ((M : Matrix (ι ⊕ ι) (ι ⊕ ι) F) * ((M⁻¹ : GL (ι ⊕ ι) F) : Matrix (ι ⊕ ι) (ι ⊕ ι) F)) *
        JJ * ((M : Matrix (ι ⊕ ι) (ι ⊕ ι) F) * ((M⁻¹ : GL (ι ⊕ ι) F) : Matrix (ι ⊕ ι) (ι ⊕ ι) F)) :=
            by
    rw [cj_mul]; simp only [Matrix.mul_assoc]
  rw [hM, h1, cj_one, Matrix.one_mul, Matrix.mul_one] at key
  exact key

theorem uh_conj_mem (hσ : ∀ x, σ (σ x) = x) {M : GL (ι ⊕ ι) F} (hM : IsGU σ M) (φ : F ≃+* F)
    (hφ : ∀ x, φ (σ x) = σ (φ x)) (g : UH σ ι) :
    M * glMap φ (g : GL (ι ⊕ ι) F) * M⁻¹ ∈ UH σ ι := by
  have hMi := isGU_inv hσ hM
  unfold IsGU at hM hMi
  rw [mem_UH]
  refine ⟨?_, ?_⟩
  · have hg := g.2.1
    have hg' : cj σ (((g : GL (ι ⊕ ι) F) : Matrix (ι ⊕ ι) (ι ⊕ ι) F).map φ) * JJ *
        (((g : GL (ι ⊕ ι) F) : Matrix (ι ⊕ ι) (ι ⊕ ι) F).map φ) = JJ := by
      have := congrArg (fun X : Matrix (ι ⊕ ι) (ι ⊕ ι) F => X.map φ) hg
      simp only [Matrix.map_mul, J_map] at this
      rw [cj_map φ hφ]
      exact this
    simp only [Units.val_mul, glMap_val, cj_mul]
    calc _ = cj σ ((M⁻¹ : GL (ι ⊕ ι) F) : Matrix (ι ⊕ ι) (ι ⊕ ι) F) *
          (cj σ (((g : GL (ι ⊕ ι) F) : Matrix (ι ⊕ ι) (ι ⊕ ι) F).map φ) *
              (cj σ (M : Matrix (ι ⊕ ι) (ι ⊕ ι) F) * JJ *
            (M : Matrix (ι ⊕ ι) (ι ⊕ ι) F)) * (((g : GL (ι ⊕ ι) F) : Matrix (ι ⊕ ι) (ι ⊕ ι) F).map
                φ)) *
          ((M⁻¹ : GL (ι ⊕ ι) F) : Matrix (ι ⊕ ι) (ι ⊕ ι) F) := by
            simp only [Matrix.mul_assoc]
        _ = JJ := by
            rw [hM, hg']
            simpa using hMi
  · have := g.2.2
    simp only [Units.val_mul]
    rw [Matrix.det_mul, Matrix.det_mul, glMap_val]
    have h1 : ((M : Matrix (ι ⊕ ι) (ι ⊕ ι) F)).det * (((M⁻¹ : GL (ι ⊕ ι) F)) : Matrix (ι ⊕ ι)
        (ι ⊕ ι) F).det = 1 := by
      rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
    rw [mul_comm, ← mul_assoc, ← mul_comm ((M : Matrix (ι ⊕ ι) (ι ⊕ ι) F).det), h1, one_mul]
    have e : ((((g : GL (ι ⊕ ι) F) : Matrix (ι ⊕ ι) (ι ⊕ ι) F)).map φ).det =
        φ ((((g : GL (ι ⊕ ι) F) : Matrix (ι ⊕ ι) (ι ⊕ ι) F)).det) :=
      (RingHom.map_det (φ : F →+* F) _).symm
    rw [e, this, map_one]

theorem isGU_glMap (φ : F ≃+* F) (hφ : ∀ x, φ (σ x) = σ (φ x)) {M : GL (ι ⊕ ι) F} (hM : IsGU σ M) :
    IsGU σ (glMap φ M) := by
  unfold IsGU at *
  have := congrArg (fun X : Matrix (ι ⊕ ι) (ι ⊕ ι) F => X.map φ) hM
  simp only [Matrix.map_mul, J_map] at this
  rw [glMap_val, cj_map φ hφ]
  exact this

theorem symm_comm (φ : F ≃+* F) (hφ : ∀ x, φ (σ x) = σ (φ x)) : ∀ x, φ.symm (σ x) = σ (φ.symm x) :=
    by
  intro x
  apply φ.injective
  simp [hφ]

/-- The homomorphism `g ↦ M φ(g) M⁻¹` of `UH`. -/
@[expose] noncomputable def uhHom (hσ : ∀ x, σ (σ x) = x) (M : GL (ι ⊕ ι) F) (hM : IsGU σ M)
    (φ : F ≃+* F) (hφ : ∀ x, φ (σ x) = σ (φ x)) : UH σ ι →* UH σ ι where
  toFun g := ⟨M * glMap φ (g : GL (ι ⊕ ι) F) * M⁻¹, uh_conj_mem hσ hM φ hφ g⟩
  map_one' := by
    apply Subtype.ext
    simp
  map_mul' g h := by
    apply Subtype.ext
    simp [mul_assoc]

theorem uhHom_val (hσ : ∀ x, σ (σ x) = x) (M : GL (ι ⊕ ι) F) (hM : IsGU σ M) (φ : F ≃+* F)
    (hφ : ∀ x, φ (σ x) = σ (φ x)) (g : UH σ ι) :
    ((uhHom hσ M hM φ hφ g : UH σ ι) : GL (ι ⊕ ι) F) = M * glMap φ (g : GL (ι ⊕ ι) F) * M⁻¹ := rfl

theorem glMap_symm_glMap (φ : F ≃+* F) (g : GL (ι ⊕ ι) F) : glMap φ.symm (glMap φ g) = g := by
  apply Units.ext
  ext i j
  simp [glMap_val]

theorem glMap_glMap_symm (φ : F ≃+* F) (g : GL (ι ⊕ ι) F) : glMap φ (glMap φ.symm g) = g := by
  apply Units.ext
  ext i j
  simp [glMap_val]

/-- The automorphism `g ↦ M φ(g) M⁻¹` of `UH`. -/
@[expose] noncomputable def uhAut (hσ : ∀ x, σ (σ x) = x) (M : GL (ι ⊕ ι) F) (hM : IsGU σ M)
    (φ : F ≃+* F) (hφ : ∀ x, φ (σ x) = σ (φ x)) : MulAut (UH σ ι) :=
  MulEquiv.mk' ⟨uhHom hσ M hM φ hφ,
    uhHom hσ (glMap φ.symm M⁻¹) (isGU_glMap φ.symm (symm_comm φ hφ) (isGU_inv hσ hM)) φ.symm
      (symm_comm φ hφ), fun g => by
        apply Subtype.ext
        simp only [uhHom_val, map_mul, map_inv, glMap_symm_glMap, inv_inv]
        group, fun g => by
        apply Subtype.ext
        simp only [uhHom_val, map_mul, map_inv, glMap_glMap_symm, inv_inv]
        group⟩ (uhHom hσ M hM φ hφ).map_mul

theorem uhAut_val (hσ : ∀ x, σ (σ x) = x) (M : GL (ι ⊕ ι) F) (hM : IsGU σ M) (φ : F ≃+* F)
    (hφ : ∀ x, φ (σ x) = σ (φ x)) (g : UH σ ι) :
    ((uhAut hσ M hM φ hφ g : UH σ ι) : GL (ι ⊕ ι) F) = M * glMap φ (g : GL (ι ⊕ ι) F) * M⁻¹ := rfl

section Levi

/-- `diag(a, (a*)⁻¹)` as an element of `GL`, for any `a ∈ GL_ι(F)`. -/
@[expose] noncomputable def leviGL (σ : F ≃+* F) (a : GL ι F) : GL (ι ⊕ ι) F :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (leviMat σ a) (by
    have h1 : ((a : Matrix ι ι F)).det * (((a⁻¹ : GL ι F)) : Matrix ι ι F).det = 1 := by
      rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
    have hne : (a : Matrix ι ι F).det ≠ 0 := by
      intro h0; rw [h0, zero_mul] at h1; exact zero_ne_one h1
    rw [leviMat, Matrix.det_fromBlocks_zero₂₁, det_cj]
    have : ((a⁻¹ : GL ι F) : Matrix ι ι F).det = ((a : Matrix ι ι F).det)⁻¹ :=
      eq_inv_of_mul_eq_one_right h1
    rw [this, map_inv₀]
    exact mul_ne_zero hne (inv_ne_zero ((map_ne_zero σ).mpr hne)))

theorem leviGL_val (σ : F ≃+* F) (a : GL ι F) :
    ((leviGL σ a : GL (ι ⊕ ι) F) : Matrix (ι ⊕ ι) (ι ⊕ ι) F) = leviMat σ a := rfl

theorem isGU_leviGL (hσ : ∀ x, σ (σ x) = x) (a : GL ι F) : IsGU σ (leviGL σ a) := by
  unfold IsGU
  rw [leviGL_val]
  have h1 : ((a⁻¹ : GL ι F) : Matrix ι ι F) * (a : Matrix ι ι F) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have h2 : cj σ (a : Matrix ι ι F) * cj σ ((a⁻¹ : GL ι F) : Matrix ι ι F) = 1 := by
    rw [← cj_mul, h1, cj_one]
  simp only [leviMat, NikolovSegal.Quasisimple.Width.SU.J, cj_fromBlocks, cj_zero,
    fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul,
    zero_add, add_zero, cj_cj hσ, h1, h2]

/-- The standard automorphism of `UH`: conjugation by `diag(u at i, 1, …)`-Levi element and the
field automorphism `φ`. -/
@[expose] noncomputable def stdAut (hσ : ∀ x, σ (σ x) = x) (a : GL ι F) (φ : F ≃+* F)
    (hφ : ∀ x, φ (σ x) = σ (φ x)) : MulAut (UH σ ι) :=
  uhAut hσ (leviGL σ a) (isGU_leviGL hσ a) φ hφ

end Levi

section Radical

open Matrix NikolovSegal.Quasisimple.Width.SU

theorem leviGL_inv (hσ : ∀ x, σ (σ x) = x) (a : GL ι F) : (leviGL σ a)⁻¹ = leviGL σ a⁻¹ := by
  rw [inv_eq_iff_mul_eq_one]
  apply Units.ext
  have h1 : (a : Matrix ι ι F) * ((a⁻¹ : GL ι F) : Matrix ι ι F) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have h1' : ((a⁻¹ : GL ι F) : Matrix ι ι F) * (a : Matrix ι ι F) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have h2 : cj σ (a : Matrix ι ι F) * cj σ ((a⁻¹ : GL ι F) : Matrix ι ι F) = 1 := by
    rw [← cj_mul, h1', cj_one]
  have h3 : cj σ ((a⁻¹ : GL ι F) : Matrix ι ι F) * cj σ (a : Matrix ι ι F) = 1 := by
    rw [← cj_mul, h1, cj_one]
  rw [Units.val_mul, leviGL_val, leviGL_val, Units.val_one]
  simp only [leviMat, inv_inv, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    zero_add, h1, h3]
  exact fromBlocks_one

/-- `a S^φ a*` for `S` skew-hermitian. -/
@[expose] def twS (hσ : IsUnitaryInvolution σ) (a : Matrix ι ι F) (φ : F ≃+* F)
    (hφ : ∀ x, φ (σ x) = σ (φ x)) (S : skew σ ι) : skew σ ι :=
  ⟨a * (S : Matrix ι ι F).map φ * cj σ a, by
    have hS := (mem_skew σ).1 S.2
    rw [mem_skew, cj_mul, cj_mul, cj_cj' hσ, cj_map φ hφ, hS]
    simp [Matrix.map_neg, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]⟩

theorem twS_coe (hσ : IsUnitaryInvolution σ) (a : Matrix ι ι F) (φ : F ≃+* F)
    (hφ : ∀ x, φ (σ x) = σ (φ x)) (S : skew σ ι) :
    ((twS hσ a φ hφ S : skew σ ι) : Matrix ι ι F) = a * (S : Matrix ι ι F).map φ * cj σ a := rfl

theorem stdAut_uPl (hσ : IsUnitaryInvolution σ) (a : GL ι F) (φ : F ≃+* F)
    (hφ : ∀ x, φ (σ x) = σ (φ x)) (S : skew σ ι) :
    stdAut hσ.invol a φ hφ (uPl σ S) = uPl σ (twS hσ (a : Matrix ι ι F) φ hφ S) := by
  apply Subtype.ext
  apply Units.ext
  show ((leviGL σ a * glMap φ ((uPl σ S : UH σ ι) : GL (ι ⊕ ι) F) * (leviGL σ a)⁻¹ : GL (ι ⊕ ι) F) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) F) = _
  rw [leviGL_inv hσ.invol]
  have h1 : ((a⁻¹ : GL ι F) : Matrix ι ι F) * (a : Matrix ι ι F) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have h1' : (a : Matrix ι ι F) * ((a⁻¹ : GL ι F) : Matrix ι ι F) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have h3 : cj σ ((a⁻¹ : GL ι F) : Matrix ι ι F) * cj σ (a : Matrix ι ι F) = 1 := by
    rw [← cj_mul, h1', cj_one]
  have hu : (((uPl σ S : UH σ ι) : GL (ι ⊕ ι) F) : Matrix (ι ⊕ ι) (ι ⊕ ι) F) =
      fromBlocks 1 (S : Matrix ι ι F) 0 1 := uPl_mat σ S
  have hu2 : (((uPl σ (twS hσ (a : Matrix ι ι F) φ hφ S) : UH σ ι) : GL (ι ⊕ ι) F) :
      Matrix (ι ⊕ ι) (ι ⊕ ι) F) = fromBlocks 1 ((a : Matrix ι ι F) * (S : Matrix ι ι F).map φ * cj σ
          (a : Matrix ι ι F)) 0 1 :=
    uPl_mat σ _
  rw [hu2]
  simp only [Units.val_mul, leviGL_val, glMap_val, hu, leviMat, inv_inv]
  rw [Matrix.fromBlocks_map, Matrix.map_one _ (map_zero φ) (map_one φ), Matrix.map_zero _
      (map_zero φ)]
  simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul,
    add_zero, zero_add, h1, h1', h3]

end Radical

end NikolovSegal.Quasisimple.LargeField.U
