module

public import LeanEval.NikolovSegal.Inputs.Quasisimple.Width.SU.Odd.Radical

/-!
# The automorphism `g ↦ Jo g Jo` and the lower radical (node `wSU-odd-omega`)
-/

public section

namespace NikolovSegal.Quasisimple.Width.SU

open Matrix CFSG.ClassicalGroups.Unitary

variable {F : Type*} [Field F] {σ : F ≃+* F} {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem cj_Jo (hσ : IsUnitaryInvolution σ) : cj σ (Jo : Matrix (ι ⊕ Unit ⊕ ι) (ι ⊕ Unit ⊕ ι) F) =
    Jo := by
  rw [Jo, cj_blk3]
  congr 1 <;> (try simp [cj_one, cj_zero]) <;> rfl

theorem det_Jo_sq : (Jo : Matrix (ι ⊕ Unit ⊕ ι) (ι ⊕ Unit ⊕ ι) F).det *
    (Jo : Matrix (ι ⊕ Unit ⊕ ι) (ι ⊕ Unit ⊕ ι) F).det = 1 := by
  rw [← det_mul, Jo_mul_Jo, det_one]

theorem Jo_mul_Jo_mul (M : Matrix (ι ⊕ Unit ⊕ ι) (ι ⊕ Unit ⊕ ι) F) : Jo * (Jo * M) = M := by
  rw [← Matrix.mul_assoc, Jo_mul_Jo, Matrix.one_mul]

/-- Conjugation by `Jo`. -/
@[expose] noncomputable def omega (hσ : IsUnitaryInvolution σ) (g : UHo σ ι) : UHo σ ι :=
  mkUHo σ (Jo * UHo.mat g * Jo)
    (by
      have h1 := UHo.cj_J_mul g
      rw [cj_mul, cj_mul, cj_Jo hσ]
      simp only [Matrix.mul_assoc]
      rw [Jo_mul_Jo_mul]
      have h1' : cj σ (UHo.mat g) * (Jo * UHo.mat g) = Jo := by rw [← Matrix.mul_assoc]; exact h1
      calc Jo * (cj σ (UHo.mat g) * (Jo * (UHo.mat g * Jo)))
          = Jo * ((cj σ (UHo.mat g) * (Jo * UHo.mat g)) * Jo) := by simp only [Matrix.mul_assoc]
        _ = Jo := by rw [h1', Jo_mul_Jo, Matrix.mul_one])
    (by
      rw [det_mul, det_mul, UHo.det_mat, mul_one, mul_comm, det_Jo_sq])

theorem omega_mat (hσ : IsUnitaryInvolution σ) (g : UHo σ ι) :
    UHo.mat (omega hσ g) = Jo * UHo.mat g * Jo := rfl

theorem omega_mul (hσ : IsUnitaryInvolution σ) (g h : UHo σ ι) :
    omega hσ (g * h) = omega hσ g * omega hσ h := by
  apply UHo.ext_mat
  rw [UHo.mat_mul, omega_mat, omega_mat, omega_mat, UHo.mat_mul]
  calc Jo * (UHo.mat g * UHo.mat h) * Jo
      = Jo * UHo.mat g * (Jo * (Jo * (UHo.mat h * Jo))) := by
        rw [Jo_mul_Jo_mul]; simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- `omega` as a monoid homomorphism. -/
@[expose] noncomputable def omegaHom (hσ : IsUnitaryInvolution σ) : UHo σ ι →* UHo σ ι where
  toFun := omega hσ
  map_one' := by
    apply UHo.ext_mat
    rw [omega_mat, UHo.mat_one, Matrix.mul_one, Jo_mul_Jo]
  map_mul' := omega_mul hσ

theorem omega_rho (hσ : IsUnitaryInvolution σ) (v : ι → F) (S : Matrix ι ι F) (h) :
    omega hσ (rho σ hσ v S h) = lam σ hσ (fun i => - σ (v i)) S
      (by
        have : (fun i => σ (-σ (v i))) = fun i => -v i := by ext i; simp [hσ.invol]
        rw [this]
        have e : vecMulVec (fun i => -v i) (fun i => -σ (v i)) =
                                                       vecMulVec v (fun i => σ (v i)) := by
          ext x y; simp [vecMulVec_apply]
        rw [e]; exact h) := by
  apply UHo.ext_mat
  rw [omega_mat, rho_mat, lam_mat, Jo, blk3_mul, blk3_mul]
  congr 1
  all_goals first
    | (simp [hσ.invol]; done)
    | skip

theorem lam_isCommProd_three (hσ : IsUnitaryInvolution σ) (hcard : 2 ≤ Fintype.card ι)
    (y : ι → F) (T : Matrix ι ι F) (hT : T + cj σ T + vecMulVec (fun i => σ (y i)) y = 0) :
    Width.IsCommProd 3 (lam σ hσ y T hT) := by
  have hcond : T + cj σ T + vecMulVec (fun i => - σ (y i)) (fun i => σ (-σ (y i))) = 0 := by
    have : vecMulVec (fun i => - σ (y i)) (fun i => σ (-σ (y i))) =
        vecMulVec (fun i => σ (y i)) y := by
      ext x z; simp [vecMulVec_apply, hσ.invol]
    rw [this]; exact hT
  have h := (rho_isCommProd_three hσ hcard (fun i => - σ (y i)) T hcond).map (omegaHom hσ)
  have e : omegaHom hσ (rho σ hσ (fun i => - σ (y i)) T hcond) = lam σ hσ y T hT := by
    change omega hσ _ = _
    rw [omega_rho]
    exact lam_congr hσ (by ext i; simp [hσ.invol]) rfl _ _
  rwa [e] at h

end NikolovSegal.Quasisimple.Width.SU
