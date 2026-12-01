module

public import Mathlib
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.U.Odd.Transport
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.U.Hilbert90

/-!
# Standard form of the automorphisms of `UO σ (Fin k)` (node `lfUO-stdform`)
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.UO

open NikolovSegal.Quasisimple.Width.SU CFSG.ClassicalGroups.Unitary
open Matrix hiding J
open NikolovSegal.Quasisimple.LargeField.U (det_J)
open CFSG.LieType.BorelTits (unitaryInvolution)

variable {F : Type} [Field F] {σ : F ≃+* F} {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem det_GramO : (GramO F ι).det ≠ 0 := by
  rw [GramO, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
  exact det_J

theorem gu_norm_detO {M : GL (XO ι) F} (hM : IsGUO σ M) :
    σ (M.val.det) * M.val.det = 1 := by
  have h := congrArg Matrix.det hM
  rw [Matrix.det_mul, Matrix.det_mul, det_cj] at h
  have hJ := det_GramO (F := F) (ι := ι)
  have : (σ M.val.det * M.val.det - 1) * (GramO F ι).det = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h1 | h1
  · linear_combination h1
  · exact absurd h1 hJ

theorem det_dgO_one (d : Fˣ) : (dgM F ι 1 (d : F)).det = d := by
  simp [dgM, Matrix.det_diagonal, Fintype.prod_sum_type]

theorem decompO (hσ : IsUnitaryInvolution σ) {M : GL (XO ι) F} (hM : IsGUO σ M) :
    ∃ (g : UO σ ι) (d : Fˣ) (hd : σ (d : F) * d = 1),
      M = (g : GL (XO ι) F) * dgO ι 1 d := by
  have hd0 : M.val.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det _).1 M.isUnit |>.ne_zero
  set d : Fˣ := Units.mk0 M.val.det hd0 with hd
  have hnorm : σ (d : F) * d = 1 := gu_norm_detO hM
  have hT : IsGUO σ (dgO ι 1 d : GL (XO ι) F) := isGUO_dgO (by simp) hnorm
  have hTi := isGUO_inv hσ.invol hT
  have hg : IsGUO σ (M * (dgO ι 1 d)⁻¹) := by
    unfold IsGUO at hM hTi ⊢
    simp only [Units.val_mul, cj_mul]
    calc _ = cj σ (((dgO ι 1 d)⁻¹ : GL (XO ι) F) : Matrix _ _ F) *
          (cj σ (M : Matrix _ _ F) * GramO F ι * (M : Matrix _ _ F)) *
          (((dgO ι 1 d)⁻¹ : GL (XO ι) F) : Matrix _ _ F) := by simp only [Matrix.mul_assoc]
      _ = GramO F ι := by rw [hM]; exact hTi
  have hdet : (M * (dgO ι 1 d)⁻¹ : GL (XO ι) F).val.det = 1 := by
    have h1 : (dgM F ι 1 (d : F)).det = d := det_dgO_one d
    have h2 : ((dgO ι 1 d)⁻¹ : GL (XO ι) F).val.det * (dgM F ι 1 (d : F)).det = 1 := by
      rw [← Matrix.det_mul, show (dgM F ι 1 (d : F)) = (dgO ι 1 d : GL (XO ι) F).val from rfl,
        ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one]
    have hdinv : ((dgO ι 1 d)⁻¹ : GL (XO ι) F).val.det = (d : F)⁻¹ := by
      rw [h1] at h2; exact eq_inv_of_mul_eq_one_left h2
    rw [Units.val_mul, Matrix.det_mul, hdinv]
    have hdv : (d : F) = M.val.det := by rw [hd]; simp
    rw [← hdv]
    exact mul_inv_cancel₀ d.ne_zero
  refine ⟨⟨M * (dgO ι 1 d)⁻¹, hg, hdet⟩, d, hnorm, ?_⟩
  simp


variable [Finite F] {p f : ℕ} [Fact p.Prime] [CharP F p]

local notation "σσ" => unitaryInvolution F p f

theorem uo_std_form (hK : Nat.card F = (p ^ f) ^ 2) {k : ℕ} (hk : 3 ≤ k + 1 + k)
    (hnq : (k + 1 + k, p ^ f) ≠ (3, 2)) (β : MulAut (UO σσ (Fin k))) :
    ∃ (g : UO σσ (Fin k)) (π : StdParO σσ),
      β = MulAut.conj g * stdAutO (isUnitaryInvolution_unitaryInvolution hK).invol π := by
  have hσ := isUnitaryInvolution_unitaryInvolution hK
  obtain ⟨M, hM, φ, hφ, rfl⟩ := uo_aut_form hK hk hnq β
  obtain ⟨g, d, hd, hMg⟩ := decompO hσ hM
  refine ⟨g, ⟨d, hd, φ, hφ⟩, ?_⟩
  subst hMg
  ext1 x
  apply Subtype.ext
  rw [uoAut_val, MulAut.mul_apply, MulAut.conj_apply]
  have h1 : ((stdAutO hσ.invol ⟨d, hd, φ, hφ⟩ x : UO σσ (Fin k)) : GL (XO (Fin k)) F) =
      (dgO (Fin k) 1 d : GL (XO (Fin k)) F) * glMapO φ (x : GL (XO (Fin k)) F) *
        (dgO (Fin k) 1 d : GL (XO (Fin k)) F)⁻¹ := rfl
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, h1]
  simp only [map_mul, map_inv, _root_.mul_inv_rev, mul_assoc]

end NikolovSegal.Quasisimple.LargeField.UO
