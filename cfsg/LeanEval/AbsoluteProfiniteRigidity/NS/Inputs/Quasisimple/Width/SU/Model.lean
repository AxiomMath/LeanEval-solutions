module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.Basic
public import CFSG.ClassicalGroups.Unitary.Form
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# The hyperbolic unitary group `UH σ ι` (node `wSU-model`)

`UH σ ι ≤ GL_{ι ⊕ ι}(F)`: determinant one matrices `g` with `g* J g = J`, `J = [[0,1],[1,0]]`,
`g* = (σ g)ᵀ`. It is the even-dimensional special unitary group `SU_{2m}` of the hyperbolic form
(`ι = Fin m`); `Transport.lean` identifies it with the corpus `SU σ (m + m)`.

Subgroups of the Siegel parabolic: `uPl S = [[1,S],[0,1]]` (`S* = -S`), `lMi T = [[1,0],[T,1]]`
(`T* = -T`), `levi a = diag(a, (a*)⁻¹)` (`σ (det a) = det a`).
-/

public section

namespace NikolovSegal.Quasisimple.Width.SU

open Matrix

variable {F : Type*} [Field F] (σ : F ≃+* F)

section Conj

variable {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]

/-- Conjugate transpose with respect to `σ`. -/
@[expose] def cj (A : Matrix m n F) : Matrix n m F := (A.map σ).transpose

@[simp] theorem cj_apply (A : Matrix m n F) (i : n) (j : m) : cj σ A i j = σ (A j i) := rfl

theorem cj_mul (A : Matrix m n F) (B : Matrix n p F) : cj σ (A * B) = cj σ B * cj σ A := by
  simp only [cj, Matrix.map_mul, transpose_mul]

theorem cj_add (A B : Matrix m n F) : cj σ (A + B) = cj σ A + cj σ B := by
  ext i j; simp

theorem cj_sub (A B : Matrix m n F) : cj σ (A - B) = cj σ A - cj σ B := by
  ext i j; simp

theorem cj_neg (A : Matrix m n F) : cj σ (-A) = -cj σ A := by
  ext i j; simp

theorem cj_zero : cj σ (0 : Matrix m n F) = 0 := by
  ext i j; simp

theorem cj_smul (c : F) (A : Matrix m n F) : cj σ (c • A) = σ c • cj σ A := by
  ext i j; simp

variable {σ}

theorem cj_cj (hσ : ∀ x, σ (σ x) = x) (A : Matrix m n F) : cj σ (cj σ A) = A := by
  ext i j; simp [hσ]

variable (σ)

theorem cj_one [DecidableEq m] : cj σ (1 : Matrix m m F) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h, eq_comm]

theorem det_cj [DecidableEq m] (A : Matrix m m F) : (cj σ A).det = σ A.det := by
  rw [cj, det_transpose, ← RingEquiv.coe_toRingHom, RingHom.map_det]
  rfl

theorem cj_fromBlocks [DecidableEq m] [DecidableEq n]
    (A : Matrix m m F) (B : Matrix m n F) (C : Matrix n m F) (D : Matrix n n F) :
    cj σ (fromBlocks A B C D) = fromBlocks (cj σ A) (cj σ C) (cj σ B) (cj σ D) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp

theorem cj_diagonal [DecidableEq m] (d : m → F) : cj σ (diagonal d) = diagonal (σ ∘ d) := by
  ext i j
  by_cases h : i = j <;> simp [diagonal_apply, h, eq_comm]

end Conj

section Group

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Gram matrix `[[0,1],[1,0]]` of the hyperbolic form. -/
@[expose] def J : Matrix (ι ⊕ ι) (ι ⊕ ι) F := fromBlocks 0 1 1 0

theorem cj_J (hσ : ∀ x, σ (σ x) = x) : cj σ (J : Matrix (ι ⊕ ι) (ι ⊕ ι) F) = J := by
  simp [J, cj_fromBlocks, cj_zero, cj_one]

/-- `SU_{2m}` of the hyperbolic form, as a subgroup of `GL_{ι ⊕ ι}(F)`. -/
@[expose] def UH (ι : Type*) [Fintype ι] [DecidableEq ι] : Subgroup (GL (ι ⊕ ι) F) where
  carrier := {g | cj σ (g : Matrix (ι ⊕ ι) (ι ⊕ ι) F) * J * (g : Matrix (ι ⊕ ι) (ι ⊕ ι) F) = J ∧
    (g : Matrix (ι ⊕ ι) (ι ⊕ ι) F).det = 1}
  mul_mem' {A B} hA hB := by
    refine ⟨?_, by rw [Units.val_mul, det_mul, hA.2, hB.2, one_mul]⟩
    have e : cj σ ((A : Matrix (ι ⊕ ι) (ι ⊕ ι) F) * (B : Matrix (ι ⊕ ι) (ι ⊕ ι) F)) * J *
        ((A : Matrix (ι ⊕ ι) (ι ⊕ ι) F) * (B : Matrix (ι ⊕ ι) (ι ⊕ ι) F)) =
        cj σ (B : Matrix (ι ⊕ ι) (ι ⊕ ι) F) *
          (cj σ (A : Matrix (ι ⊕ ι) (ι ⊕ ι) F) * J * (A : Matrix (ι ⊕ ι) (ι ⊕ ι) F)) *
            (B : Matrix (ι ⊕ ι) (ι ⊕ ι) F) := by
      rw [cj_mul]
      simp only [Matrix.mul_assoc]
    rw [Units.val_mul, e, hA.1, hB.1]
  one_mem' := ⟨by simp [cj_one], by simp⟩
  inv_mem' {A} hA := by
    have hAB : (A : Matrix (ι ⊕ ι) (ι ⊕ ι) F) * ((A⁻¹ : GL (ι ⊕ ι) F) : Matrix _ _ F) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    refine ⟨?_, ?_⟩
    · have key : cj σ ((A⁻¹ : GL (ι ⊕ ι) F) : Matrix _ _ F) *
          (cj σ (A : Matrix (ι ⊕ ι) (ι ⊕ ι) F) * J * (A : Matrix _ _ F)) *
            ((A⁻¹ : GL (ι ⊕ ι) F) : Matrix _ _ F) =
          cj σ ((A : Matrix _ _ F) * ((A⁻¹ : GL (ι ⊕ ι) F) : Matrix _ _ F)) * J *
            ((A : Matrix _ _ F) * ((A⁻¹ : GL (ι ⊕ ι) F) : Matrix _ _ F)) := by
        rw [cj_mul]
        simp only [Matrix.mul_assoc]
      rw [hA.1, hAB, cj_one, Matrix.one_mul, Matrix.mul_one] at key
      exact key
    · have := congrArg Matrix.det hAB
      rw [det_mul, det_one, hA.2, one_mul] at this
      exact this


theorem mem_UH {g : GL (ι ⊕ ι) F} : g ∈ UH σ ι ↔
    cj σ (g : Matrix (ι ⊕ ι) (ι ⊕ ι) F) * J * (g : Matrix (ι ⊕ ι) (ι ⊕ ι) F) = J ∧
      (g : Matrix (ι ⊕ ι) (ι ⊕ ι) F).det = 1 := Iff.rfl

/-- The underlying matrix of an element of `UH`. -/
@[expose] def UH.mat {σ : F ≃+* F} (g : UH σ ι) : Matrix (ι ⊕ ι) (ι ⊕ ι) F := ((g : GL (ι ⊕ ι) F) : Matrix _ _ F)

theorem UH.ext_mat {σ : F ≃+* F} {g h : UH σ ι} (e : UH.mat g = UH.mat h) : g = h :=
  Subtype.ext (Units.ext e)

theorem UH.mat_mul {σ : F ≃+* F} (g h : UH σ ι) : UH.mat (g * h) = UH.mat g * UH.mat h := rfl

theorem UH.mat_one {σ : F ≃+* F} : UH.mat (1 : UH σ ι) = 1 := rfl

theorem UH.cj_J_mul {σ : F ≃+* F} (g : UH σ ι) : cj σ (UH.mat g) * J * UH.mat g = J := g.2.1

theorem UH.det_mat {σ : F ≃+* F} (g : UH σ ι) : (UH.mat g).det = 1 := g.2.2

/-- Build an element of `UH` from a matrix. -/
@[expose] noncomputable def mkUH (M : Matrix (ι ⊕ ι) (ι ⊕ ι) F)
    (h1 : cj σ M * J * M = J) (h2 : M.det = 1) : UH σ ι :=
  ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero M (by rw [h2]; exact one_ne_zero), h1, h2⟩

theorem mkUH_mat (M : Matrix (ι ⊕ ι) (ι ⊕ ι) F) (h1 : cj σ M * J * M = J) (h2 : M.det = 1) :
    UH.mat (mkUH σ M h1 h2) = M := rfl


variable (ι) in
/-- Skew-hermitian matrices `S* = -S`. -/
@[expose] def skew : AddSubgroup (Matrix ι ι F) where
  carrier := {S | cj σ S = -S}
  zero_mem' := by simp [cj_zero]
  add_mem' {S T} hS hT := by
    simp only [Set.mem_setOf_eq] at *
    rw [cj_add, hS, hT, neg_add]
  neg_mem' {S} hS := by
    simp only [Set.mem_setOf_eq] at *
    rw [cj_neg, hS]

theorem mem_skew {S : Matrix ι ι F} : S ∈ skew σ ι ↔ cj σ S = -S := Iff.rfl

theorem mem_skew' {S : Matrix ι ι F} : S ∈ skew σ ι ↔ cj σ S + S = 0 := by
  rw [mem_skew, add_eq_zero_iff_eq_neg]

/-- `u(S) = [[1,S],[0,1]]` for skew-hermitian `S`. -/
@[expose] noncomputable def uPl (S : skew σ ι) : UH σ ι :=
  mkUH σ (fromBlocks 1 (S : Matrix ι ι F) 0 1)
    (by
      have h := (mem_skew' σ).1 S.2
      simp only [J, cj_fromBlocks, cj_one, cj_zero, fromBlocks_multiply, Matrix.mul_zero,
        Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, zero_add, add_zero]
      rw [add_comm, h])
    (by rw [det_fromBlocks_zero₂₁]; simp)

/-- `l(T) = [[1,0],[T,1]]` for skew-hermitian `T`. -/
@[expose] noncomputable def lMi (T : skew σ ι) : UH σ ι :=
  mkUH σ (fromBlocks 1 0 (T : Matrix ι ι F) 1)
    (by
      have h := (mem_skew' σ).1 T.2
      simp only [J, cj_fromBlocks, cj_one, cj_zero, fromBlocks_multiply, Matrix.mul_zero,
        Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, zero_add, add_zero]
      rw [h])
    (by rw [det_fromBlocks_zero₁₂]; simp)


section Levi

open CFSG.ClassicalGroups.Unitary

theorem cj_cj' {σ : F ≃+* F} (hσ : IsUnitaryInvolution σ) (A : Matrix ι ι F) :
    cj σ (cj σ A) = A := cj_cj hσ.invol A

/-- `diag(a, cj a⁻¹)` for `a ∈ GL_ι(F)`. -/
@[expose] noncomputable def leviMat (σ : F ≃+* F) (a : GL ι F) : Matrix (ι ⊕ ι) (ι ⊕ ι) F :=
  fromBlocks (a : Matrix ι ι F) 0 0 (cj σ ((a⁻¹ : GL ι F) : Matrix ι ι F))

/-- `diag(a, (a*)⁻¹)` for `a ∈ GL_ι(F)` with `det a ∈ Fix σ`. -/
@[expose] noncomputable def levi {σ : F ≃+* F} (hσ : IsUnitaryInvolution σ) (a : GL ι F)
    (h : σ (a : Matrix ι ι F).det = (a : Matrix ι ι F).det) : UH σ ι :=
  mkUH σ (leviMat σ a)
    (by
      have h1 : ((a⁻¹ : GL ι F) : Matrix ι ι F) * (a : Matrix ι ι F) = 1 := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      have h2 : cj σ (a : Matrix ι ι F) * cj σ ((a⁻¹ : GL ι F) : Matrix ι ι F) = 1 := by
        rw [← cj_mul, h1, cj_one]
      simp only [leviMat, J, cj_fromBlocks, cj_zero, fromBlocks_multiply, Matrix.mul_zero,
        Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, zero_add, add_zero, cj_cj' hσ, h1, h2])
    (by
      have h1 : ((a : Matrix ι ι F)).det * (((a⁻¹ : GL ι F) : Matrix ι ι F)).det = 1 := by
        rw [← det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, det_one]
      have hne : (a : Matrix ι ι F).det ≠ 0 := by
        intro h0; rw [h0, zero_mul] at h1; exact zero_ne_one h1
      rw [leviMat, det_fromBlocks_zero₂₁, det_cj]
      have : ((a⁻¹ : GL ι F) : Matrix ι ι F).det = ((a : Matrix ι ι F).det)⁻¹ :=
        eq_inv_of_mul_eq_one_right h1
      rw [this, map_inv₀, h, mul_inv_cancel₀ hne])

theorem levi_mat {σ : F ≃+* F} (hσ : IsUnitaryInvolution σ) (a : GL ι F) (h) :
    UH.mat (levi hσ a h) = leviMat σ a := rfl

theorem uPl_mat (S : skew σ ι) : UH.mat (uPl σ S) = fromBlocks 1 (S : Matrix ι ι F) 0 1 := rfl

theorem lMi_mat (T : skew σ ι) : UH.mat (lMi σ T) = fromBlocks 1 0 (T : Matrix ι ι F) 1 := rfl

theorem uPl_mul (S T : skew σ ι) : uPl σ S * uPl σ T = uPl σ (S + T) := by
  apply UH.ext_mat
  simp [UH.mat_mul, uPl_mat, fromBlocks_multiply, add_comm]

theorem lMi_mul (S T : skew σ ι) : lMi σ S * lMi σ T = lMi σ (S + T) := by
  apply UH.ext_mat
  simp [UH.mat_mul, lMi_mat, fromBlocks_multiply, add_comm]

theorem uPl_zero : uPl σ (0 : skew σ ι) = 1 := by
  apply UH.ext_mat
  simp [uPl_mat, UH.mat_one, fromBlocks_one]

theorem lMi_zero : lMi σ (0 : skew σ ι) = 1 := by
  apply UH.ext_mat
  simp [lMi_mat, UH.mat_one, fromBlocks_one]

theorem uPl_neg (S : skew σ ι) : (uPl σ S)⁻¹ = uPl σ (-S) := by
  rw [inv_eq_iff_mul_eq_one, uPl_mul, add_neg_cancel, uPl_zero]

theorem lMi_neg (S : skew σ ι) : (lMi σ S)⁻¹ = lMi σ (-S) := by
  rw [inv_eq_iff_mul_eq_one, lMi_mul, add_neg_cancel, lMi_zero]

/-- `a S a*` for `S` skew-hermitian is skew-hermitian. -/
@[expose] def skewConj {σ : F ≃+* F} (hσ : IsUnitaryInvolution σ) (a : Matrix ι ι F) (S : skew σ ι) :
    skew σ ι :=
  ⟨a * (S : Matrix ι ι F) * cj σ a, by
    have hS := (mem_skew σ).1 S.2
    rw [mem_skew, cj_mul, cj_mul, cj_cj' hσ, hS]
    simp [Matrix.mul_assoc]⟩

theorem skewConj_coe {σ : F ≃+* F} (hσ : IsUnitaryInvolution σ) (a : Matrix ι ι F) (S : skew σ ι) :
    ((skewConj hσ a S : skew σ ι) : Matrix ι ι F) = a * (S : Matrix ι ι F) * cj σ a := rfl

theorem levi_mul_uPl {σ : F ≃+* F} (hσ : IsUnitaryInvolution σ) (a : GL ι F) (h)
    (S : skew σ ι) :
    levi hσ a h * uPl σ S = uPl σ (skewConj hσ (a : Matrix ι ι F) S) * levi hσ a h := by
  have h1 : ((a⁻¹ : GL ι F) : Matrix ι ι F) * (a : Matrix ι ι F) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have h2 : cj σ (a : Matrix ι ι F) * cj σ ((a⁻¹ : GL ι F) : Matrix ι ι F) = 1 := by
    rw [← cj_mul, h1, cj_one]
  apply UH.ext_mat
  simp only [UH.mat_mul, levi_mat, uPl_mat, leviMat, fromBlocks_multiply, skewConj_coe,
    Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, add_zero, zero_add]
  congr 1
  rw [Matrix.mul_assoc, Matrix.mul_assoc, h2, Matrix.mul_one]

/-- `a* S a` for `S` skew-hermitian is skew-hermitian. -/
@[expose] def skewConj' {σ : F ≃+* F} (hσ : IsUnitaryInvolution σ) (a : Matrix ι ι F) (S : skew σ ι) :
    skew σ ι :=
  ⟨cj σ a * (S : Matrix ι ι F) * a, by
    have hS := (mem_skew σ).1 S.2
    rw [mem_skew, cj_mul, cj_mul, cj_cj' hσ, hS]
    simp [Matrix.mul_assoc]⟩

theorem skewConj'_coe {σ : F ≃+* F} (hσ : IsUnitaryInvolution σ) (a : Matrix ι ι F) (S : skew σ ι) :
    ((skewConj' hσ a S : skew σ ι) : Matrix ι ι F) = cj σ a * (S : Matrix ι ι F) * a := rfl

theorem levi_mul_lMi {σ : F ≃+* F} (hσ : IsUnitaryInvolution σ) (a : GL ι F) (h)
    (T : skew σ ι) :
    levi hσ a h * lMi σ T =
      lMi σ (skewConj' hσ (((a⁻¹ : GL ι F)) : Matrix ι ι F) T) * levi hσ a h := by
  have h1 : ((a⁻¹ : GL ι F) : Matrix ι ι F) * (a : Matrix ι ι F) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  apply UH.ext_mat
  simp only [UH.mat_mul, levi_mat, lMi_mat, leviMat, fromBlocks_multiply, skewConj'_coe,
    Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, add_zero, zero_add]
  congr 1
  rw [Matrix.mul_assoc, Matrix.mul_assoc, h1, Matrix.mul_one]

theorem comm_levi_uPl {σ : F ≃+* F} (hσ : IsUnitaryInvolution σ) (a : GL ι F) (h)
    (T : skew σ ι) :
    levi hσ a h * uPl σ T * (levi hσ a h)⁻¹ * (uPl σ T)⁻¹ =
      uPl σ (skewConj hσ (a : Matrix ι ι F) T - T) := by
  have e : levi hσ a h * uPl σ T * (levi hσ a h)⁻¹ =
      uPl σ (skewConj hσ (a : Matrix ι ι F) T) := by
    rw [mul_inv_eq_iff_eq_mul]
    exact levi_mul_uPl hσ a h T
  rw [e, uPl_neg, uPl_mul, sub_eq_add_neg]

theorem comm_levi_lMi {σ : F ≃+* F} (hσ : IsUnitaryInvolution σ) (a : GL ι F) (h)
    (T : skew σ ι) :
    levi hσ a h * lMi σ T * (levi hσ a h)⁻¹ * (lMi σ T)⁻¹ =
      lMi σ (skewConj' hσ (((a⁻¹ : GL ι F)) : Matrix ι ι F) T - T) := by
  have e : levi hσ a h * lMi σ T * (levi hσ a h)⁻¹ =
      lMi σ (skewConj' hσ (((a⁻¹ : GL ι F)) : Matrix ι ι F) T) := by
    rw [mul_inv_eq_iff_eq_mul]
    exact levi_mul_lMi hσ a h T
  rw [e, lMi_neg, lMi_mul, sub_eq_add_neg]

theorem uPl_mul_levi {σ : F ≃+* F} (hσ : IsUnitaryInvolution σ) (a : GL ι F) (h)
    (Y : skew σ ι) :
    uPl σ Y * levi hσ a h =
      levi hσ a h * uPl σ (skewConj hσ (((a⁻¹ : GL ι F)) : Matrix ι ι F) Y) := by
  have h1 : (a : Matrix ι ι F) * ((a⁻¹ : GL ι F) : Matrix ι ι F) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have h2 : cj σ ((a⁻¹ : GL ι F) : Matrix ι ι F) * cj σ (a : Matrix ι ι F) = 1 := by
    rw [← cj_mul, h1, cj_one]
  rw [levi_mul_uPl hσ a h]
  have : skewConj hσ (a : Matrix ι ι F) (skewConj hσ (((a⁻¹ : GL ι F)) : Matrix ι ι F) Y) = Y := by
    apply Subtype.ext
    simp only [skewConj_coe]
    calc (a : Matrix ι ι F) * (((a⁻¹ : GL ι F) : Matrix ι ι F) * (Y : Matrix ι ι F) *
          cj σ ((a⁻¹ : GL ι F) : Matrix ι ι F)) * cj σ (a : Matrix ι ι F)
        = ((a : Matrix ι ι F) * ((a⁻¹ : GL ι F) : Matrix ι ι F)) * (Y : Matrix ι ι F) *
          (cj σ ((a⁻¹ : GL ι F) : Matrix ι ι F) * cj σ (a : Matrix ι ι F)) := by
            simp only [Matrix.mul_assoc]
      _ = Y := by rw [h1, h2]; simp
  rw [this]

theorem lMi_mul_levi {σ : F ≃+* F} (hσ : IsUnitaryInvolution σ) (a : GL ι F) (h)
    (Y : skew σ ι) :
    lMi σ Y * levi hσ a h =
      levi hσ a h * lMi σ (skewConj' hσ (a : Matrix ι ι F) Y) := by
  have h1 : (a : Matrix ι ι F) * ((a⁻¹ : GL ι F) : Matrix ι ι F) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have h2 : cj σ ((a⁻¹ : GL ι F) : Matrix ι ι F) * cj σ (a : Matrix ι ι F) = 1 := by
    rw [← cj_mul, h1, cj_one]
  rw [levi_mul_lMi hσ a h]
  have : skewConj' hσ (((a⁻¹ : GL ι F)) : Matrix ι ι F) (skewConj' hσ (a : Matrix ι ι F) Y) = Y := by
    apply Subtype.ext
    simp only [skewConj'_coe]
    calc cj σ ((a⁻¹ : GL ι F) : Matrix ι ι F) * (cj σ (a : Matrix ι ι F) * (Y : Matrix ι ι F) *
          (a : Matrix ι ι F)) * ((a⁻¹ : GL ι F) : Matrix ι ι F)
        = (cj σ ((a⁻¹ : GL ι F) : Matrix ι ι F) * cj σ (a : Matrix ι ι F)) * (Y : Matrix ι ι F) *
          ((a : Matrix ι ι F) * ((a⁻¹ : GL ι F) : Matrix ι ι F)) := by
            simp only [Matrix.mul_assoc]
      _ = Y := by rw [h1, h2]; simp
  rw [this]

end Levi

end Group

end NikolovSegal.Quasisimple.Width.SU
