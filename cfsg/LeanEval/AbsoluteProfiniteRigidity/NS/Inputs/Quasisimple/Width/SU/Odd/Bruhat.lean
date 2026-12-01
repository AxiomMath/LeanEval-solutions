module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.SU.Odd.Calc
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.SU.Bruhat

/-!
# Bruhat decomposition for the odd Siegel parabolic (node `wSU-odd-bruhat`)
-/

public section

namespace NikolovSegal.Quasisimple.Width.SU

open Matrix CFSG.ClassicalGroups.Unitary

variable {F : Type*} [Field F] {σ : F ≃+* F} {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem Jo_mul_Jo : (Jo : Matrix (ι ⊕ Unit ⊕ ι) (ι ⊕ Unit ⊕ ι) F) * Jo = 1 := by
  rw [Jo, blk3_mul, blk3_one]
  congr 1 <;> simp

/-- A block-diagonal-at-the-corner element of `UHo` is a Levi element. -/
theorem exists_leviO_of_corner (hσ : IsUnitaryInvolution σ) (g : UHo σ ι) (A : Matrix ι ι F)
    (δ : F) (e : ι → F) (f : ι → F) (D : Matrix ι ι F)
    (hg : UHo.mat g = blk3 A 0 0 0 δ e 0 f D) : ∃ a : GL ι F, g = leviO σ hσ a := by
  have h1 := UHo.cj_J_mul g
  rw [hg, cj_blk3, Jo, blk3_mul, blk3_mul] at h1
  have h1' := blk3_inj h1
  simp [cj_zero, cj_one, vecMulVec_zero, zero_vecMulVec] at h1'
  obtain ⟨hf₀, hD₀, -, hδ, he₀, -, -, -⟩ := h1'
  have hz : (fun _ : ι => (0 : F)) = 0 := rfl
  have hf : cj σ A *ᵥ f = 0 := by
    have := hf₀; rw [hz, smul_zero, zero_add] at this; exact this
  have hD : cj σ A * D = 1 := by
    have := hD₀; rw [hz, zero_vecMulVec, zero_add] at this; exact this
  have he : σ δ • e = 0 := by
    have := he₀; rw [hz, zero_vecMul, add_zero] at this; exact this
  have hDA : D * cj σ A = 1 := mul_eq_one_comm.1 hD
  have hf0 : f = 0 := by
    have : f = D *ᵥ (cj σ A *ᵥ f) := by
      rw [Matrix.mulVec_mulVec, hDA, Matrix.one_mulVec]
    rw [this, hf]; simp
  have hδ0 : δ ≠ 0 := by rintro rfl; simp at hδ
  have he0 : e = 0 := by
    have : σ δ ≠ 0 := (map_ne_zero σ).2 hδ0
    simpa [this] using he
  subst hf0 he0
  clear hf₀ hD₀ he₀
  have hdetA : A.det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hD
    rw [det_mul, det_cj, h0, map_zero, zero_mul, det_one] at this
    exact zero_ne_one this
  let a : GL ι F := Matrix.GeneralLinearGroup.mkOfDetNeZero A hdetA
  have ha : (a : Matrix ι ι F) = A := rfl
  have hAi : ((a⁻¹ : GL ι F) : Matrix ι ι F) = A⁻¹ := by
    rw [Matrix.coe_units_inv, ha]
  have hAAi : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.2 hdetA)
  have hDe : D = cj σ A⁻¹ := by
    have h2 : cj σ A * cj σ A⁻¹ = 1 := by rw [← cj_mul, hAAi, cj_one]
    calc D = D * (cj σ A * cj σ A⁻¹) := by rw [h2, Matrix.mul_one]
      _ = (D * cj σ A) * cj σ A⁻¹ := by rw [Matrix.mul_assoc]
      _ = cj σ A⁻¹ := by rw [hDA, Matrix.one_mul]
  have hδd : δ = dOf σ a := by
    have h1 : (UHo.mat g).det = 1 := UHo.det_mat g
    rw [hg, det_blk3_upper, hDe, det_cj] at h1
    have hdet' : A⁻¹.det = (A.det)⁻¹ := by
      rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    rw [hdet', map_inv₀] at h1
    have h2 : σ A.det ≠ 0 := (map_ne_zero σ).2 hdetA
    rw [dOf, ha]
    field_simp at h1 ⊢
    linear_combination h1
  refine ⟨a, UHo.ext_mat ?_⟩
  rw [hg, leviO_mat, leviOMat, hAi, hδd, ha, hDe]

/-- The first column and first row of an element of `UHo` are isotropic. -/
theorem UHo.rel (hσ : IsUnitaryInvolution σ) (g : UHo σ ι) {A : Matrix ι ι F} {b : ι → F}
    {B : Matrix ι ι F} {c : ι → F} {δ : F} {e : ι → F} {C : Matrix ι ι F} {f : ι → F}
    {D : Matrix ι ι F} (hg : UHo.mat g = blk3 A b B c δ e C f D) :
    cj σ A * C + vecMulVec (fun i => σ (c i)) c + cj σ C * A = 0 ∧
      A * cj σ B + vecMulVec b (fun i => σ (b i)) + B * cj σ A = 0 := by
  have h1 := UHo.cj_J_mul g
  have hN : (Jo * cj σ (UHo.mat g) * Jo) * UHo.mat g = 1 := by
    calc (Jo * cj σ (UHo.mat g) * Jo) * UHo.mat g = Jo * (cj σ (UHo.mat g) * Jo * UHo.mat g) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h1, Jo_mul_Jo]
  have hN' := mul_eq_one_comm.1 hN
  have h2 : UHo.mat g * Jo * cj σ (UHo.mat g) = Jo := by
    calc UHo.mat g * Jo * cj σ (UHo.mat g) = (UHo.mat g * (Jo * cj σ (UHo.mat g) * Jo)) * Jo := by
          simp only [Matrix.mul_assoc, Jo_mul_Jo, Matrix.mul_one]
      _ = Jo := by rw [hN', Matrix.one_mul]
  rw [hg, cj_blk3, Jo, blk3_mul, blk3_mul] at h1
  rw [hg, cj_blk3, Jo, blk3_mul, blk3_mul] at h2
  have e1 := (blk3_inj h1).1
  have e2 := (blk3_inj h2).1
  refine ⟨?_, ?_⟩
  · have h := e1
    simp [cj_zero, cj_one] at h
    convert h using 1
    abel
  · have h := e2
    simp [cj_zero, cj_one] at h
    convert h using 1
    abel

theorem corner_aux (A Ai C B : Matrix ι ι F) (b c : ι → F) (δ : F) (e f : ι → F) (D : Matrix ι ι F)
    (σ' : F ≃+* F) (h1 : Ai * A = 1) (h1' : A * Ai = 1) :
    ∃ (δ₂ : F) (e₂ f₂ : ι → F) (D₂ : Matrix ι ι F),
      blk3 1 0 0 (-(c ᵥ* Ai)) 1 0 (-(C * Ai) - vecMulVec (fun i => σ' ((c ᵥ* Ai) i)) (c ᵥ* Ai))
          (fun i => σ' ((c ᵥ* Ai) i)) 1 *
        blk3 A b B c δ e C f D *
        blk3 1 (-(Ai *ᵥ b)) (-(Ai * B) - vecMulVec (Ai *ᵥ b) (fun i => σ' ((Ai *ᵥ b) i))) 0 1
          (fun i => σ' ((Ai *ᵥ b) i)) 0 0 1 =
      blk3 A 0 0 0 δ₂ e₂ 0 f₂ D₂ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  rotate_right
  rw [blk3_mul, blk3_mul]
  congr 1
  case e_a11 =>
    simp
  case e_a12 =>
    simp [Matrix.mulVec_neg, Matrix.mulVec_mulVec, h1']
  case e_a13 =>
    simp [Matrix.mul_sub, Matrix.mul_neg, ← Matrix.mul_assoc, h1', Matrix.mul_vecMulVec, Matrix.mulVec_mulVec]
  case e_a21 =>
    simp [Matrix.neg_vecMul, Matrix.vecMul_vecMul, h1]
  case e_a22 => rfl
  case e_a23 => rfl
  case e_a31 =>
    simp only [Matrix.one_mul, Matrix.mul_one, vecMulVec_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      Matrix.smul_mulVec, zero_vecMulVec, zero_add, Matrix.mul_zero]
    rw [sub_mul, neg_mul, Matrix.mul_assoc, h1, Matrix.mul_one, Matrix.vecMulVec_mul,
      Matrix.vecMul_vecMul, h1, Matrix.vecMul_one]
    abel
  case e_a32 => rfl
  case e_a33 => rfl

theorem bruhat_aux_o (hσ : IsUnitaryInvolution σ) (g : UHo σ ι) {A : Matrix ι ι F} {b : ι → F}
    {B : Matrix ι ι F} {c : ι → F} {δ : F} {e : ι → F} {C : Matrix ι ι F} {f : ι → F}
    {D : Matrix ι ι F} (hg : UHo.mat g = blk3 A b B c δ e C f D) (hA : IsUnit A.det) :
    ∃ (a : GL ι F) (y : ι → F) (T : Matrix ι ι F)
      (hT : T + cj σ T + vecMulVec (fun i => σ (y i)) y = 0) (v' : ι → F) (S' : Matrix ι ι F)
      (hS : S' + cj σ S' + vecMulVec v' (fun i => σ (v' i)) = 0),
      g = lam σ hσ y T hT * leviO σ hσ a * rho σ hσ v' S' hS := by
  obtain ⟨R1, R2⟩ := UHo.rel hσ g hg
  have h1 : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hA
  have h1' : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA
  have h2 : cj σ A⁻¹ * cj σ A = 1 := by rw [← cj_mul, h1', cj_one]
  have h2' : cj σ A * cj σ A⁻¹ = 1 := by rw [← cj_mul, h1, cj_one]
  have hT : C * A⁻¹ + cj σ (C * A⁻¹) + vecMulVec (fun i => σ ((c ᵥ* A⁻¹) i)) (c ᵥ* A⁻¹) = 0 := by
    have e : cj σ A⁻¹ * (cj σ A * C + vecMulVec (fun i => σ (c i)) c + cj σ C * A) * A⁻¹ =
        C * A⁻¹ + cj σ (C * A⁻¹) + vecMulVec (fun i => σ ((c ᵥ* A⁻¹) i)) (c ᵥ* A⁻¹) := by
      rw [vecMulVec_vecMul hσ, cj_mul]
      have : cj σ A⁻¹ * (cj σ A * C + vecMulVec (fun i => σ (c i)) c + cj σ C * A) * A⁻¹ =
          (cj σ A⁻¹ * cj σ A) * C * A⁻¹ + cj σ A⁻¹ * vecMulVec (fun i => σ (c i)) c * A⁻¹ +
            cj σ A⁻¹ * cj σ C * (A * A⁻¹) := by noncomm_ring
      rw [this, h2, h1', Matrix.one_mul, Matrix.mul_one]
      abel
    rw [← e, R1]; simp
  have hS : A⁻¹ * B + cj σ (A⁻¹ * B) + vecMulVec (A⁻¹ *ᵥ b) (fun i => σ ((A⁻¹ *ᵥ b) i)) = 0 := by
    have e : A⁻¹ * (A * cj σ B + vecMulVec b (fun i => σ (b i)) + B * cj σ A) * cj σ A⁻¹ =
        A⁻¹ * B + cj σ (A⁻¹ * B) + vecMulVec (A⁻¹ *ᵥ b) (fun i => σ ((A⁻¹ *ᵥ b) i)) := by
      rw [cj_mulVec_vecMulVec hσ, cj_mul]
      have : A⁻¹ * (A * cj σ B + vecMulVec b (fun i => σ (b i)) + B * cj σ A) * cj σ A⁻¹ =
          (A⁻¹ * A) * cj σ B * cj σ A⁻¹ + A⁻¹ * vecMulVec b (fun i => σ (b i)) * cj σ A⁻¹ +
            A⁻¹ * B * (cj σ A * cj σ A⁻¹) := by noncomm_ring
      rw [this, h1, h2', Matrix.one_mul, Matrix.mul_one]
      abel
    rw [← e, R2]; simp
  obtain ⟨δ₂, e₂, f₂, D₂, hcorner⟩ := corner_aux A A⁻¹ C B b c δ e f D σ h1 h1'
  set L := lam σ hσ (c ᵥ* A⁻¹) (C * A⁻¹) hT with hL
  set R := rho σ hσ (A⁻¹ *ᵥ b) (A⁻¹ * B) hS with hR
  have hmat : UHo.mat (L⁻¹ * g * R⁻¹) = blk3 A 0 0 0 δ₂ e₂ 0 f₂ D₂ := by
    rw [UHo.mat_mul, UHo.mat_mul, hL, hR, lam_inv, rho_inv, lam_mat, rho_mat, hg]
    simp only [Pi.neg_apply, map_neg, neg_neg]
    exact hcorner
  obtain ⟨a, ha⟩ := exists_leviO_of_corner hσ (L⁻¹ * g * R⁻¹) A δ₂ e₂ f₂ D₂ hmat
  refine ⟨a, c ᵥ* A⁻¹, C * A⁻¹, hT, A⁻¹ *ᵥ b, A⁻¹ * B, hS, ?_⟩
  calc g = L * (L⁻¹ * g * R⁻¹) * R := by group
    _ = L * leviO σ hσ a * R := by rw [ha]

end NikolovSegal.Quasisimple.Width.SU
