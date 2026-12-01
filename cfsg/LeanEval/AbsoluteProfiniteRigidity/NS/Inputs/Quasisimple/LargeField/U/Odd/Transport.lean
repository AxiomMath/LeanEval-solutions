module

public import Mathlib
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.U.Odd.Equiv
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.U.AutSU
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.U.Odd.Std

/-!
# `UO σ (Fin k) ≃* SU σ (k+1+k)` and the form of the automorphisms (node `lfUO-transport`)
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.UO

open NikolovSegal.Quasisimple.Width.SU CFSG.ClassicalGroups.Unitary CFSG.LieType.Universal.Unitary
open Matrix hiding J
open NikolovSegal.Quasisimple.LargeField.U (su_aut_antidiag)

variable {F : Type} [Field F]

/-- reindexing isomorphism `GL_{XO} ≃ GL_{k+1+k}` -/
@[expose] noncomputable def reindexGLO (k : ℕ) : GL (XO (Fin k)) F ≃* GL (Fin (k + 1 + k)) F :=
  Units.mapEquiv (Matrix.reindexAlgEquiv F F (oddEquiv k)).toMulEquiv

theorem reindexGLO_coe (k : ℕ) (g : GL (XO (Fin k)) F) :
    ((reindexGLO k g : GL (Fin (k + 1 + k)) F) : Matrix (Fin (k + 1 + k)) (Fin (k + 1 + k)) F) =
      Matrix.reindex (oddEquiv k) (oddEquiv k) (g : Matrix (XO (Fin k)) (XO (Fin k)) F) := rfl

theorem reindex_gramO (k : ℕ) :
    Matrix.reindex (oddEquiv k) (oddEquiv k) (GramO F (Fin k)) = antidiag (k + 1 + k) := by
  ext x y
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [gram_eq]; simp

theorem reindex_cjO (σ : F ≃+* F) (k : ℕ) (M : Matrix (XO (Fin k)) (XO (Fin k)) F) :
    Matrix.reindex (oddEquiv k) (oddEquiv k) (cj σ M) =
      conjTr σ (Matrix.reindex (oddEquiv k) (oddEquiv k) M) := by
  ext x y; simp [conjTr, cj]

theorem reindex_mulO (k : ℕ) (A B : Matrix (XO (Fin k)) (XO (Fin k)) F) :
    Matrix.reindex (oddEquiv k) (oddEquiv k) (A * B) =
      Matrix.reindex (oddEquiv k) (oddEquiv k) A * Matrix.reindex (oddEquiv k) (oddEquiv k) B := by
  simp [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]

theorem mem_SU_iff_O (σ : F ≃+* F) (k : ℕ) (g : GL (XO (Fin k)) F) :
    g ∈ UO σ (Fin k) ↔ reindexGLO k g ∈ SU σ (k + 1 + k) := by
  rw [mem_UO, mem_SU, reindexGLO_coe, det_reindex_self]
  refine and_comm.trans (and_congr_right fun _ => ?_)
  constructor
  · intro h2
    rw [← reindex_cjO, ← reindex_gramO, ← reindex_mulO, ← reindex_mulO, h2]
  · intro h
    rw [← reindex_cjO, ← reindex_gramO, ← reindex_mulO, ← reindex_mulO] at h
    exact (Matrix.reindex (oddEquiv k) (oddEquiv k)).injective h

/-- `UO ≃ SU` -/
@[expose] noncomputable def uoSU (σ : F ≃+* F) (k : ℕ) : UO σ (Fin k) ≃* SU σ (k + 1 + k) where
  toFun u := ⟨reindexGLO k u.1, (mem_SU_iff_O σ k _).1 u.2⟩
  invFun g := ⟨(reindexGLO k).symm g.1, (mem_SU_iff_O σ k _).2 (by simpa using g.2)⟩
  left_inv u := by ext1; simp
  right_inv g := by ext1; simp
  map_mul' u v := by ext1; simp


open CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher (glAut coe_glAut)
open CFSG.LieType.BorelTits (unitaryInvolution unitaryInvolution_apply)

theorem reindexGLO_glMapO (k : ℕ) (φ : F ≃+* F) (x : GL (XO (Fin k)) F) :
    reindexGLO k (glMapO φ x) = glAut φ (reindexGLO k x) := by
  apply Units.ext
  rw [reindexGLO_coe, glMapO_val, coe_glAut, reindexGLO_coe]
  ext i j
  simp [Matrix.reindex_apply]

theorem isGUO_of_reindex (σ : F ≃+* F) (k : ℕ) (A : GL (Fin (k + 1 + k)) F)
    (hA : conjTr σ A.val * antidiag (k + 1 + k) * A.val = antidiag (k + 1 + k)) :
    IsGUO σ ((reindexGLO k).symm A) := by
  unfold IsGUO
  apply (Matrix.reindex (oddEquiv k) (oddEquiv k)).injective
  rw [reindex_mulO, reindex_mulO, reindex_cjO, reindex_gramO]
  have : Matrix.reindex (oddEquiv k) (oddEquiv k) (((reindexGLO k).symm A : GL (XO (Fin k)) F) :
      Matrix (XO (Fin k)) (XO (Fin k)) F) = A.val := by
    rw [← reindexGLO_coe]; simp
  rw [this]
  exact hA

variable [Finite F] {p f : ℕ} [Fact p.Prime] [CharP F p]

local notation "σσ" => unitaryInvolution F p f

theorem uo_aut_form (hK : Nat.card F = (p ^ f) ^ 2) {k : ℕ} (hk : 3 ≤ k + 1 + k)
    (hnq : (k + 1 + k, p ^ f) ≠ (3, 2)) (β : MulAut (UO σσ (Fin k))) :
    ∃ (M : GL (XO (Fin k)) F) (hM : IsGUO σσ M) (φ : F ≃+* F)
      (hφ : ∀ x, φ (σσ x) = σσ (φ x)),
      β = uoAut (isUnitaryInvolution_unitaryInvolution hK).invol M hM φ hφ := by
  let e := uoSU σσ k
  obtain ⟨A, φ, hAU, hA⟩ := su_aut_antidiag hK hk hnq (e.symm.trans (β.trans e))
  have hφ : ∀ x, φ (σσ x) = σσ (φ x) := by
    intro x
    rw [unitaryInvolution_apply, unitaryInvolution_apply, map_pow]
  refine ⟨(reindexGLO k).symm A, isGUO_of_reindex σσ k A hAU, φ, hφ, ?_⟩
  ext1 g
  apply Subtype.ext
  rw [uoAut_val]
  have h1 := hA (e g)
  have h2 : ((e.symm.trans (β.trans e)) (e g) : SU σσ (k + 1 + k)) = e (β g) := by simp
  rw [h2] at h1
  have h3 : ((e (β g) : SU σσ (k + 1 + k)) : GL (Fin (k + 1 + k)) F) = reindexGLO k ((β g : UO σσ (Fin k)) : GL _ F) := rfl
  have h4 : ((e g : SU σσ (k + 1 + k)) : GL (Fin (k + 1 + k)) F) = reindexGLO k (g : GL _ F) := rfl
  rw [h3, h4] at h1
  have h5 : ((β g : UO σσ (Fin k)) : GL (XO (Fin k)) F) =
      (reindexGLO k).symm (A * glAut φ (reindexGLO k (g : GL _ F)) * A⁻¹) := by
    rw [← h1]; simp
  rw [h5, map_mul, map_mul, map_inv, ← reindexGLO_glMapO]
  simp

end NikolovSegal.Quasisimple.LargeField.UO
