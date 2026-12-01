module

public import Mathlib
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.SU.Model

/-!
# The odd special unitary group `UO σ ι` (node `lfUO-model`)

`UO σ ι ≤ GL_{(ι ⊕ ι) ⊕ Unit}(F)`: determinant-one matrices preserving the Gram matrix
`diag(J, 1)` (`SU_{2m+1}`).  The unipotent radical of the stabiliser of the isotropic space `⟨e_i⟩` is a
Heisenberg group `{u(v,S)}`, `S + S* = -v v*`.
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.UO

open NikolovSegal.Quasisimple.Width.SU
open Matrix hiding J

variable {F : Type*} [Field F] {σ : F ≃+* F} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The index type `(ι ⊕ ι) ⊕ Unit`. -/
abbrev XO (ι : Type*) := (ι ⊕ ι) ⊕ Unit

/-- Gram matrix `diag(J, 1)`. -/
@[expose] def GramO (F : Type*) [Field F] (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Matrix (XO ι) (XO ι) F := fromBlocks J 0 0 1

/-- column vector supported on `ι ⊕ ι` -/
@[expose] def colV (v : ι ⊕ ι → F) : Matrix (ι ⊕ ι) Unit F := Matrix.of fun x _ => v x

/-- row vector on `ι ⊕ ι` -/
@[expose] def rowV (v : ι ⊕ ι → F) : Matrix Unit (ι ⊕ ι) F := Matrix.of fun _ x => v x

theorem cj_colV (v : ι ⊕ ι → F) : cj σ (colV v) = rowV (fun x => σ (v x)) := by
  ext i j; simp [colV, rowV]

theorem cj_rowV (v : ι ⊕ ι → F) : cj σ (rowV v) = colV (fun x => σ (v x)) := by
  ext i j; simp [colV, rowV]

/-- `SU_{2m+1}` of the Gram matrix `diag(J,1)`. -/
@[expose] def UO (σ : F ≃+* F) (ι : Type*) [Fintype ι] [DecidableEq ι] : Subgroup (GL (XO ι) F) where
  carrier := {g | cj σ (g : Matrix (XO ι) (XO ι) F) * GramO F ι * (g : Matrix (XO ι) (XO ι) F) = GramO F ι ∧
    (g : Matrix (XO ι) (XO ι) F).det = 1}
  mul_mem' {A B} hA hB := by
    refine ⟨?_, by rw [Units.val_mul, det_mul, hA.2, hB.2, one_mul]⟩
    have e : cj σ ((A : Matrix (XO ι) (XO ι) F) * (B : Matrix (XO ι) (XO ι) F)) * GramO F ι *
        ((A : Matrix (XO ι) (XO ι) F) * (B : Matrix (XO ι) (XO ι) F)) =
        cj σ (B : Matrix (XO ι) (XO ι) F) *
          (cj σ (A : Matrix (XO ι) (XO ι) F) * GramO F ι * (A : Matrix (XO ι) (XO ι) F)) *
            (B : Matrix (XO ι) (XO ι) F) := by
      rw [cj_mul]
      simp only [Matrix.mul_assoc]
    rw [Units.val_mul, e, hA.1, hB.1]
  one_mem' := ⟨by simp [cj_one], by simp⟩
  inv_mem' {A} hA := by
    have hAB : (A : Matrix (XO ι) (XO ι) F) * ((A⁻¹ : GL (XO ι) F) : Matrix _ _ F) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    refine ⟨?_, ?_⟩
    · have key : cj σ ((A⁻¹ : GL (XO ι) F) : Matrix _ _ F) *
          (cj σ (A : Matrix (XO ι) (XO ι) F) * GramO F ι * (A : Matrix _ _ F)) *
            ((A⁻¹ : GL (XO ι) F) : Matrix _ _ F) =
          cj σ ((A : Matrix _ _ F) * ((A⁻¹ : GL (XO ι) F) : Matrix _ _ F)) * GramO F ι *
            ((A : Matrix _ _ F) * ((A⁻¹ : GL (XO ι) F) : Matrix _ _ F)) := by
        rw [cj_mul]
        simp only [Matrix.mul_assoc]
      rw [hA.1, hAB, cj_one, Matrix.one_mul, Matrix.mul_one] at key
      exact key
    · have := congrArg Matrix.det hAB
      rw [det_mul, det_one, hA.2, one_mul] at this
      exact this

theorem mem_UO {g : GL (XO ι) F} : g ∈ UO σ ι ↔
    cj σ (g : Matrix (XO ι) (XO ι) F) * GramO F ι * (g : Matrix (XO ι) (XO ι) F) = GramO F ι ∧
      (g : Matrix (XO ι) (XO ι) F).det = 1 := Iff.rfl

/-- The underlying matrix of an element of `UO`. -/
@[expose] def UO.mat (g : UO σ ι) : Matrix (XO ι) (XO ι) F := ((g : GL (XO ι) F) : Matrix _ _ F)

theorem UO.ext_mat {g h : UO σ ι} (e : UO.mat g = UO.mat h) : g = h :=
  Subtype.ext (Units.ext e)

theorem UO.mat_mul (g h : UO σ ι) : UO.mat (g * h) = UO.mat g * UO.mat h := rfl

theorem UO.mat_one : UO.mat (1 : UO σ ι) = 1 := rfl

/-- Build an element of `UO` from a matrix. -/
@[expose] noncomputable def mkUO (σ : F ≃+* F) (M : Matrix (XO ι) (XO ι) F)
    (h1 : cj σ M * GramO F ι * M = GramO F ι) (h2 : M.det = 1) : UO σ ι :=
  ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero M (by rw [h2]; exact one_ne_zero), h1, h2⟩

theorem mkUO_mat (M : Matrix (XO ι) (XO ι) F) (h1 : cj σ M * GramO F ι * M = GramO F ι) (h2 : M.det = 1) :
    UO.mat (mkUO σ M h1 h2) = M := rfl

end NikolovSegal.Quasisimple.LargeField.UO
