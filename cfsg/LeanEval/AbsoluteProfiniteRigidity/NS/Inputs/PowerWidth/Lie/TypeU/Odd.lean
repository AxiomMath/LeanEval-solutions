module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.PowerWidth.Lie.TypeU.Even
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.SU.Odd.Main

/-!
# `SU_{2m+1}`: `q`-power width of `UHo σ ι` (node `pw-lie-u`, helper `Odd`)

Port of `Width/SU/Odd/{Radical,Omega,Levi,Main}.lean`.  Every commutator there is `[leviO(a), x]` with
`a ∈ SL_ι(F)` (`exists_radical_pair`, `exists_vector_layer`), so `64` each; `rho0`: 2 commutators (128),
`rho`, `lam`: 3 (192), Weyl element `ρλρ`: 576, `leviO` torus: two Weyl elements (1152), `leviO`: `32 + 1152`,
total `1184 + 3 · 192 = 1760`.
-/

public section

namespace NikolovSegal.PowerWidth.UPow

open Matrix CFSG.ClassicalGroups.Unitary NikolovSegal.Quasisimple.Width.SU

variable {F : Type*} [Field F] {σ : F ≃+* F} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `ℓ(a)` for `a ∈ SL_ι(F)` has width 32. -/
theorem leviO_pow_det (hσ : IsUnitaryInvolution σ) (q : ℕ)
    (hSL : PowWidthLE (SpecialLinearGroup ι F) q 32) (a : GL ι F)
    (hdet : (a : Matrix ι ι F).det = 1) : IsPowProd q 32 (leviO σ hσ a) := by
  have := (hSL ⟨(a : Matrix ι ι F), hdet⟩).map (leviOSL hσ)
  have e : leviOSL hσ ⟨(a : Matrix ι ι F), hdet⟩ = leviO σ hσ a := by
    show leviO σ hσ (Matrix.SpecialLinearGroup.toGL ⟨(a : Matrix ι ι F), hdet⟩) = leviO σ hσ a
    have hE : (Matrix.SpecialLinearGroup.toGL ⟨(a : Matrix ι ι F), hdet⟩ : GL ι F) = a :=
      Units.ext rfl
    exact leviO_congr hσ hE
  rwa [e] at this

theorem rho0_pow (hσ : IsUnitaryInvolution σ) (hcard : 2 ≤ Fintype.card ι) (q : ℕ)
    (hSL : PowWidthLE (SpecialLinearGroup ι F) q 32)
    (Z : Matrix ι ι F) (hZ : Z + cj σ Z = 0) : IsPowProd q 128 (rho0 hσ Z hZ) := by
  obtain ⟨a, a', ha, ha', hS⟩ := exists_radical_pair hσ hcard
  obtain ⟨T₁, T₂, hT⟩ := hS ⟨Z, (mem_skew' σ).2 (by rw [add_comm]; exact hZ)⟩
  have hT' : Z = ((a : Matrix ι ι F) * (T₁ : Matrix ι ι F) * cj σ (a : Matrix ι ι F) - T₁) +
      ((a' : Matrix ι ι F) * (T₂ : Matrix ι ι F) * cj σ (a' : Matrix ι ι F) - T₂) := hT
  have hsk : ∀ T : skew σ ι, (T : Matrix ι ι F) + cj σ (T : Matrix ι ι F) = 0 := fun T => by
    rw [add_comm]; exact (mem_skew' σ).1 T.2
  have hX : ∀ (b : GL ι F) (T : skew σ ι),
      ((b : Matrix ι ι F) * (T : Matrix ι ι F) * cj σ (b : Matrix ι ι F) - (T : Matrix ι ι F)) +
        cj σ ((b : Matrix ι ι F) * (T : Matrix ι ι F) * cj σ (b : Matrix ι ι F) - (T : Matrix ι ι F)) = 0 := by
    intro b T
    have h1 := (skewConj hσ (b : Matrix ι ι F) T).2
    have h2 := (skew σ ι).sub_mem h1 T.2
    have h3 := (mem_skew' σ).1 h2
    rw [skewConj_coe] at h3
    rw [add_comm]; simpa using h3
  have : rho0 hσ Z hZ = rho0 hσ _ (hX a T₁) * rho0 hσ _ (hX a' T₂) := by
    rw [rho0_mul]; exact rho0_congr hσ hT' _ _
  rw [this]
  rw [← rho0_comm hσ a T₁ (hsk T₁) rfl (hX a T₁), ← rho0_comm hσ a' T₂ (hsk T₂) rfl (hX a' T₂)]
  exact ((pow_two_comm (leviO_pow_det hσ q hSL a ha)).mul
    (pow_two_comm (leviO_pow_det hσ q hSL a' ha'))).mono (by norm_num)

theorem rho_pow (hσ : IsUnitaryInvolution σ) (hcard : 2 ≤ Fintype.card ι) (q : ℕ)
    (hSL : PowWidthLE (SpecialLinearGroup ι F) q 32)
    (v : ι → F) (S : Matrix ι ι F) (h : S + cj σ S + vecMulVec v (fun i => σ (v i)) = 0) :
    IsPowProd q 192 (rho σ hσ v S h) := by
  obtain ⟨a, N, hdet, hN⟩ := exists_vector_layer hσ hcard
  obtain ⟨Sy, hSy⟩ := exists_lift hσ (N *ᵥ v)
  obtain ⟨w, S₁, h₁, hw, hc⟩ := comm_leviO_rho hσ a (N *ᵥ v) Sy hSy
  have hd1 : dOf σ a = 1 := by simp [dOf, hdet]
  have hwv : w = v := by
    rw [hw, hd1, inv_one, one_smul, Matrix.mulVec_mulVec]
    have h2 : (a : Matrix ι ι F) * N = 1 + N := by
      have := hN
      rw [sub_mul, one_mul] at this
      rw [← this]; abel
    rw [h2, Matrix.add_mulVec, Matrix.one_mulVec]; abel
  have h₁' : S₁ + cj σ S₁ + vecMulVec v (fun i => σ (v i)) = 0 := hwv ▸ h₁
  have hc' : leviO σ hσ a * rho σ hσ (N *ᵥ v) Sy hSy * (leviO σ hσ a)⁻¹ * (rho σ hσ (N *ᵥ v) Sy hSy)⁻¹ =
      rho σ hσ v S₁ h₁' := hc.trans (rho_congr hσ hwv rfl _ _)
  have hZ : (S - S₁) + cj σ (S - S₁) = 0 := by
    rw [cj_sub]
    have : (S - S₁) + (cj σ S - cj σ S₁) = (S + cj σ S + vecMulVec v (fun i => σ (v i))) -
        (S₁ + cj σ S₁ + vecMulVec v (fun i => σ (v i))) := by abel
    rw [this, h, h₁', sub_zero]
  have hfac : rho σ hσ v S h = rho σ hσ v S₁ h₁' * rho0 hσ (S - S₁) hZ := by
    unfold rho0
    rw [rho_mul]
    exact rho_congr hσ (by simp) (by ext x y; simp [vecMulVec_apply]) _ _
  rw [hfac, ← hc']
  exact ((pow_two_comm (leviO_pow_det hσ q hSL a hdet)).mul (rho0_pow hσ hcard q hSL _ hZ)).mono
    (by norm_num)

theorem lam_pow (hσ : IsUnitaryInvolution σ) (hcard : 2 ≤ Fintype.card ι) (q : ℕ)
    (hSL : PowWidthLE (SpecialLinearGroup ι F) q 32)
    (y : ι → F) (T : Matrix ι ι F) (hT : T + cj σ T + vecMulVec (fun i => σ (y i)) y = 0) :
    IsPowProd q 192 (lam σ hσ y T hT) := by
  have hcond : T + cj σ T + vecMulVec (fun i => - σ (y i)) (fun i => σ (-σ (y i))) = 0 := by
    have : vecMulVec (fun i => - σ (y i)) (fun i => σ (-σ (y i))) =
        vecMulVec (fun i => σ (y i)) y := by
      ext x z; simp [vecMulVec_apply, hσ.invol]
    rw [this]; exact hT
  have h := (rho_pow hσ hcard q hSL (fun i => - σ (y i)) T hcond).map (omegaHom hσ)
  have e : omegaHom hσ (rho σ hσ (fun i => - σ (y i)) T hcond) = lam σ hσ y T hT := by
    change omega hσ _ = _
    rw [omega_rho]
    exact lam_congr hσ (by ext i; simp [hσ.invol]) rfl _ _
  rwa [e] at h

theorem weyl_pow (hσ : IsUnitaryInvolution σ) (hcard : 2 ≤ Fintype.card ι) (q : ℕ)
    (hSL : PowWidthLE (SpecialLinearGroup ι F) q 32) (i : ι) (a s : F)
    (hs : s + σ s + a * σ a = 0) (h0 : s ≠ 0) (h0' : σ s ≠ 0) :
    ∃ w : UHo σ ι, UHo.mat w = plane3 i !![0, 0, s; 0, -σ s / s, 0; 1 / σ s, 0, 0] ∧
      IsPowProd q 576 w := by
  have hl : 1 / σ s + σ (1 / σ s) + σ (σ a / σ s) * (σ a / σ s) = 0 := by
    simp only [map_div₀, map_one, hσ.invol]
    field_simp
    linear_combination hs
  have hz : s + σ s + (a * σ s / s) * σ (a * σ s / s) = 0 := by
    simp only [map_div₀, map_mul, hσ.invol]
    have : a * σ s / s * (σ a * s / σ s) = a * σ a := by field_simp
    rw [this]; exact hs
  refine ⟨rhoP hσ i a s hs * lamP hσ i (σ a / σ s) (1 / σ s) hl * rhoP hσ i (a * σ s / s) s hz, ?_, ?_⟩
  · rw [UHo.mat_mul, UHo.mat_mul, rhoP_mat, lamP_mat, rhoP_mat, plane3_mul, plane3_mul]
    congr 1
    have := W3 a (σ a) s (σ s) hs h0 h0'
    simp only [map_div₀, hσ.invol, map_mul]
    exact this
  · exact ((rho_pow hσ hcard q hSL _ _ _).mul (lam_pow hσ hcard q hSL _ _ _)).mul
      (rho_pow hσ hcard q hSL _ _ _) |>.mono (by norm_num)

theorem leviO_torus_pow (hσ : IsUnitaryInvolution σ) (hcard : 2 ≤ Fintype.card ι) (q : ℕ)
    (hSL : PowWidthLE (SpecialLinearGroup ι F) q 32) (i : ι)
    (δ : Fˣ) : IsPowProd q 1152 (leviO σ hσ (torusUnit i δ)) := by
  have hδ0 : (δ : F) ≠ 0 := δ.ne_zero
  have hδ0' : σ (δ : F) ≠ 0 := (map_ne_zero σ).2 hδ0
  obtain ⟨a, ha⟩ := exists_norm_neg_trace hσ (δ : F)
  obtain ⟨a2, ha2⟩ := exists_norm_neg_trace hσ (1 : F)
  obtain ⟨w1, hm1, hw1⟩ := weyl_pow hσ hcard q hSL i a δ ha hδ0 hδ0'
  obtain ⟨w2, hm2, hw2⟩ := weyl_pow hσ hcard q hSL i a2 1 ha2 one_ne_zero (by simp)
  have : leviO σ hσ (torusUnit i δ) = w1 * w2 := by
    apply UHo.ext_mat
    rw [leviO_mat, UHo.mat_mul, hm1, hm2, plane3_mul, leviOMat_torus hσ]
    congr 1
    ext x y
    fin_cases x <;> fin_cases y <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp
  rw [this]
  exact (hw1.mul hw2).mono (by norm_num)

theorem leviO_pow (hσ : IsUnitaryInvolution σ) (hcard : 3 ≤ Fintype.card ι) (q : ℕ)
    (hSL : PowWidthLE (SpecialLinearGroup ι F) q 32) (a : GL ι F) :
    IsPowProd q 1184 (leviO σ hσ a) := by
  have hne : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨i⟩ := hne
  have hdet0 : (a : Matrix ι ι F).det ≠ 0 := det_ne_zero_gl a
  set δ : Fˣ := Units.mk0 _ hdet0 with hδdef
  set a₀ : GL ι F := a * (torusUnit i δ)⁻¹ with ha₀
  have hdetT : ((torusUnit i δ : GL ι F) : Matrix ι ι F).det = δ := det_torusUnit i δ
  have hdet₀ : (a₀ : Matrix ι ι F).det = 1 := by
    have h1 : (((torusUnit i δ)⁻¹ : GL ι F) : Matrix ι ι F).det * δ = 1 := by
      rw [← hdetT, ← det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, det_one]
    rw [ha₀, Units.val_mul, det_mul]
    have h2 : (((torusUnit i δ)⁻¹ : GL ι F) : Matrix ι ι F).det = (δ : F)⁻¹ :=
      eq_inv_of_mul_eq_one_left h1
    rw [h2]; exact mul_inv_cancel₀ hdet0
  have hfac : leviO σ hσ a = leviO σ hσ a₀ * leviO σ hσ (torusUnit i δ) := by
    rw [leviO_mul]
    exact leviO_congr hσ (by rw [ha₀, inv_mul_cancel_right])
  rw [hfac]
  exact ((leviO_pow_det hσ q hSL a₀ hdet₀).mul (leviO_torus_pow hσ (by omega) q hSL i δ)).mono
    (by norm_num)

theorem UHo_pow (hσ : IsUnitaryInvolution σ) (hcard : 3 ≤ Fintype.card ι) (q : ℕ)
    (hSL : PowWidthLE (SpecialLinearGroup ι F) q 32) : PowWidthLE (UHo σ ι) q 1760 := by
  intro g
  obtain ⟨a, v₁, S₁, h₁, y, T, hT, v₂, S₂, h₂, rfl⟩ := bruhat_odd hσ g
  have h0 := leviO_pow hσ hcard q hSL a
  have h1 := rho_pow hσ (by omega) q hSL v₁ S₁ h₁
  have h2 := lam_pow hσ (by omega) q hSL y T hT
  have h3 := rho_pow hσ (by omega) q hSL v₂ S₂ h₂
  exact (((h0.mul h1).mul h2).mul h3).mono (by norm_num)

end NikolovSegal.PowerWidth.UPow
