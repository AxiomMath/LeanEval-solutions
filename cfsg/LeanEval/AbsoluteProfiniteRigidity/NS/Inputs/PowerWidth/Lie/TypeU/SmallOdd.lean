module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.PowerWidth.Lie.TypeU.SmallEven
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.SU.Odd.Levi

/-! # `SU_{2m+1}(K)`, small `m`: bounded product of `q`-th powers (node `pw-lie-u`, helper for `Small`)

`bruhat_odd`: `g = ℓ(a) ρ λ ρ`; `ℓ(a) = ℓ(a₀) ℓ(torus)` with `a₀ ∈ SL` and the torus element a product of
two Weyl elements `ρλρ` (`weyl_mat`).  Radical elements are `p`-elements (`p ∤ q`) or are handled by
`fpf_surj` with the scalar Levi element `t = ℓ(λ·1)`. -/

public section

namespace NikolovSegal.PowerWidth

open NikolovSegal.Quasisimple.Width.SU CFSG.ClassicalGroups.Unitary
open Matrix

variable {F : Type} [Field F] {σ : F ≃+* F} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The upper radical as a set. -/
@[expose] def IsRho (hσ : IsUnitaryInvolution σ) (x : UHo σ ι) : Prop :=
  ∃ (v : ι → F) (S : Matrix ι ι F) (h : S + cj σ S + vecMulVec v (fun i => σ (v i)) = 0),
    x = rho σ hσ v S h

/-- The lower radical as a set. -/
@[expose] def IsLam (hσ : IsUnitaryInvolution σ) (x : UHo σ ι) : Prop :=
  ∃ (y : ι → F) (T : Matrix ι ι F) (h : T + cj σ T + vecMulVec (fun i => σ (y i)) y = 0),
    x = lam σ hσ y T h

theorem rho_inj (hσ : IsUnitaryInvolution σ) {v v' : ι → F} {S S' : Matrix ι ι F} {h h'}
    (e : rho σ hσ v S h = rho σ hσ v' S' h') : v = v' ∧ S = S' := by
  have := congrArg UHo.mat e
  rw [rho_mat, rho_mat] at this
  obtain ⟨-, h2, h3, -⟩ := blk3_inj this
  exact ⟨h2, h3⟩

theorem lam_inj (hσ : IsUnitaryInvolution σ) {y y' : ι → F} {T T' : Matrix ι ι F} {h h'}
    (e : lam σ hσ y T h = lam σ hσ y' T' h') : y = y' ∧ T = T' := by
  have := congrArg UHo.mat e
  rw [lam_mat, lam_mat] at this
  obtain ⟨-, -, -, h4, -, -, h7, -, -⟩ := blk3_inj this
  exact ⟨h4, h7⟩

/-- The subgroup of upper radical elements. -/
@[expose] def rhoSub (hσ : IsUnitaryInvolution σ) : Subgroup (UHo σ ι) where
  carrier := {x | IsRho hσ x}
  mul_mem' := by
    rintro _ _ ⟨v, S, h, rfl⟩ ⟨v', S', h', rfl⟩
    exact ⟨_, _, _, (rho_mul hσ v v' S S' h h')⟩
  one_mem' := ⟨0, 0, by simp [cj_zero], (rho_zero_zero hσ).symm⟩
  inv_mem' := by
    rintro _ ⟨v, S, h, rfl⟩
    exact ⟨_, _, _, rho_inv hσ v S h⟩

/-- The subgroup of lower radical elements. -/
@[expose] def lamSub (hσ : IsUnitaryInvolution σ) : Subgroup (UHo σ ι) where
  carrier := {x | IsLam hσ x}
  mul_mem' := by
    rintro _ _ ⟨v, S, h, rfl⟩ ⟨v', S', h', rfl⟩
    exact ⟨_, _, _, (lam_mul hσ v v' S S' h h')⟩
  one_mem' := ⟨0, 0, by simp [cj_zero], (lam_zero_zero hσ).symm⟩
  inv_mem' := by
    rintro _ ⟨v, S, h, rfl⟩
    exact ⟨_, _, _, lam_inv hσ v S h⟩

theorem dOf_scl (hσ : IsUnitaryInvolution σ) (l : Fˣ) (h : σ (l : F) = l) :
    dOf σ (sclGLi ι l : GL ι F) = 1 := by
  have : (l : F) ^ Fintype.card ι ≠ 0 := pow_ne_zero _ l.ne_zero
  rw [dOf, det_sclGLi, map_pow, h, div_self this]

theorem mulVec_scl (l : F) (v : ι → F) : (diagonal fun _ : ι => l) *ᵥ v = l • v := by
  ext i; simp [mulVec_diagonal]

theorem vecMul_scl (l : F) (v : ι → F) : v ᵥ* (diagonal fun _ : ι => l) = l • v := by
  ext i; simp [vecMul_diagonal, mul_comm]

theorem scl_conj (c : F) (X : Matrix ι ι F) :
    (diagonal fun _ : ι => c) * X * (diagonal fun _ : ι => c) = (c * c) • X := by
  ext i j; simp [diagonal_mul, mul_diagonal]; ring

theorem tO_pow (hσ : IsUnitaryInvolution σ) (l : Fˣ) (n : ℕ) :
    (leviO σ hσ (sclGLi ι l : GL ι F)) ^ n = leviO σ hσ (sclGLi ι (l ^ n) : GL ι F) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, sclGLi_one]; exact (leviO_one hσ).symm
  | succ n ih =>
    rw [pow_succ, ih, leviO_mul, pow_succ, sclGLi_mul]

theorem orderOf_tO_dvd (hσ : IsUnitaryInvolution σ) (l : Fˣ) :
    orderOf (leviO σ hσ (sclGLi ι l : GL ι F)) ∣ orderOf l := by
  apply orderOf_dvd_of_pow_eq_one
  rw [tO_pow, pow_orderOf_eq_one, sclGLi_one]
  exact leviO_one hσ

variable [Finite F]

theorem rho_isPowProd_two {q : ℕ} (hσ : IsUnitaryInvolution σ) (l : Fˣ) (hσl : σ (l : F) = l)
    (hord : Nat.Coprime (orderOf l) q) (hl2 : (l : F) ^ 2 ≠ 1) {x : UHo σ ι}
    (hx : IsRho hσ x) : IsPowProd q 2 x := by
  set t : UHo σ ι := leviO σ hσ (sclGLi ι l) with ht
  have hl1 : (l : F) ≠ 1 := fun h => hl2 (by rw [h, one_pow])
  have hd := dOf_scl (ι := ι) hσ l hσl
  have hord' : Nat.Coprime (orderOf t) q :=
    Nat.Coprime.coprime_dvd_left (orderOf_tO_dvd hσ l) hord
  refine isPowProd_two_of_fpf (rhoSub hσ) t hord' ?_ ?_ hx
  · rintro _ ⟨v, S, h, rfl⟩
    have := leviO_mul_rho hσ (sclGLi ι l) v S h
    have h2 := mul_inv_eq_iff_eq_mul.2 this
    rw [ht, h2]
    exact ⟨_, _, _, rfl⟩
  · rintro _ ⟨v, S, h, rfl⟩ hcomm
    have e := leviO_mul_rho hσ (sclGLi ι l) v S h
    have e2 := mul_right_cancel (e.symm.trans hcomm)
    obtain ⟨e3, e4⟩ := rho_inj hσ e2
    rw [hd, inv_one, one_smul, sclGLi_coe, mulVec_scl] at e3
    rw [sclGLi_coe, cj_diagonal_fixed _ hσl, scl_conj] at e4
    have hv : v = 0 := by
      ext i
      have := congrFun e3 i
      simp only [Pi.smul_apply, smul_eq_mul] at this
      have h3 : ((l : F) - 1) * v i = 0 := by linear_combination this
      simpa [sub_eq_zero, hl1] using h3
    have hS : S = 0 := by
      ext i j
      have := congrFun (congrFun e4 i) j
      simp only [Matrix.smul_apply, smul_eq_mul] at this
      have h3 : ((l : F) ^ 2 - 1) * S i j = 0 := by linear_combination this
      have h4 : (l : F) ^ 2 - 1 ≠ 0 := sub_ne_zero.2 hl2
      simpa [h4] using h3
    subst hv hS
    exact rho_zero_zero hσ

theorem lam_isPowProd_two {q : ℕ} (hσ : IsUnitaryInvolution σ) (l : Fˣ) (hσl : σ (l : F) = l)
    (hord : Nat.Coprime (orderOf l) q) (hl2 : (l : F) ^ 2 ≠ 1) {x : UHo σ ι}
    (hx : IsLam hσ x) : IsPowProd q 2 x := by
  set t : UHo σ ι := leviO σ hσ (sclGLi ι l) with ht
  have hσl' : σ ((l⁻¹ : Fˣ) : F) = ((l⁻¹ : Fˣ) : F) := by
    rw [Units.val_inv_eq_inv_val, map_inv₀, hσl]
  have hl2' : ((l⁻¹ : Fˣ) : F) ^ 2 ≠ 1 := by
    intro h
    apply hl2
    have : ((l⁻¹ : Fˣ) : F) ^ 2 * (l : F) ^ 2 = 1 := by
      rw [← mul_pow]; simp
    rwa [h, one_mul] at this
  have hl1 : ((l⁻¹ : Fˣ) : F) ≠ 1 := fun h => hl2' (by rw [h, one_pow])
  have hd := dOf_scl (ι := ι) hσ l hσl
  have hord' : Nat.Coprime (orderOf t) q :=
    Nat.Coprime.coprime_dvd_left (orderOf_tO_dvd hσ l) hord
  refine isPowProd_two_of_fpf (lamSub hσ) t hord' ?_ ?_ hx
  · rintro _ ⟨v, S, h, rfl⟩
    have := leviO_mul_lam hσ (sclGLi ι l) v S h
    have h2 := mul_inv_eq_iff_eq_mul.2 this
    rw [ht, h2]
    exact ⟨_, _, _, rfl⟩
  · rintro _ ⟨v, S, h, rfl⟩ hcomm
    have e := leviO_mul_lam hσ (sclGLi ι l) v S h
    have e2 := mul_right_cancel (e.symm.trans hcomm)
    obtain ⟨e3, e4⟩ := lam_inj hσ e2
    rw [hd, one_smul, sclGLi_inv_coe, vecMul_scl] at e3
    rw [sclGLi_inv_coe, cj_diagonal_fixed _ hσl', scl_conj] at e4
    have hv : v = 0 := by
      ext i
      have := congrFun e3 i
      simp only [Pi.smul_apply, smul_eq_mul] at this
      have h3 : (((l⁻¹ : Fˣ) : F) - 1) * v i = 0 := by linear_combination this
      exact (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hl1)
    have hS : S = 0 := by
      ext i j
      have := congrFun (congrFun e4 i) j
      simp only [Matrix.smul_apply, smul_eq_mul] at this
      have h3 : (((l⁻¹ : Fˣ) : F) ^ 2 - 1) * S i j = 0 := by linear_combination this
      have h4 : ((l⁻¹ : Fˣ) : F) ^ 2 - 1 ≠ 0 := sub_ne_zero.2 hl2'
      exact (mul_eq_zero.1 h3).resolve_left h4
    subst hv hS
    exact lam_zero_zero hσ

section pel

variable [Nonempty ι] {p : ℕ} [Fact p.Prime] [CharP F p]

theorem blk3_up_sub_one (a12 : ι → F) (a13 : Matrix ι ι F) (a23 : ι → F) :
    blk3 1 a12 a13 0 1 a23 0 0 1 - 1 = blk3 0 a12 a13 0 0 a23 0 0 0 := by
  ext x y
  rcases x with i | ⟨⟨⟩⟩ | i <;> rcases y with j | ⟨⟨⟩⟩ | j <;> simp [blk3, Matrix.one_apply]

theorem blk3_low_sub_one (a21 : ι → F) (a31 : Matrix ι ι F) (a32 : ι → F) :
    blk3 1 0 0 a21 1 0 a31 a32 1 - 1 = blk3 0 0 0 a21 0 0 a31 a32 0 := by
  ext x y
  rcases x with i | ⟨⟨⟩⟩ | i <;> rcases y with j | ⟨⟨⟩⟩ | j <;> simp [blk3, Matrix.one_apply]

theorem blk3_up_cube (a12 : ι → F) (a13 : Matrix ι ι F) (a23 : ι → F) :
    (blk3 0 a12 a13 0 0 a23 0 0 0) ^ 3 = 0 := by
  rw [pow_succ, pow_succ, pow_one, blk3_mul, blk3_mul]
  simp
  ext x y
  rcases x with i | ⟨⟨⟩⟩ | i <;> rcases y with j | ⟨⟨⟩⟩ | j <;> simp [blk3]

theorem blk3_low_cube (a21 : ι → F) (a31 : Matrix ι ι F) (a32 : ι → F) :
    (blk3 0 0 0 a21 0 0 a31 a32 0) ^ 3 = 0 := by
  rw [pow_succ, pow_succ, pow_one, blk3_mul, blk3_mul]
  simp
  ext x y
  rcases x with i | ⟨⟨⟩⟩ | i <;> rcases y with j | ⟨⟨⟩⟩ | j <;> simp [blk3]

theorem rho_pow_sq (hσ : IsUnitaryInvolution σ) (x : UHo σ ι) (hx : IsRho hσ x) :
    x ^ (p ^ 2) = 1 := by
  obtain ⟨v, S, h, rfl⟩ := hx
  apply Subtype.ext
  rw [Subgroup.coe_pow]
  apply pow_prime_sq_eq_one_of_nilp (ι := ι ⊕ Unit ⊕ ι)
  show ((UHo.mat (rho σ hσ v S h) : Matrix _ _ F) - 1) ^ 3 = 0
  rw [rho_mat, blk3_up_sub_one, blk3_up_cube]

theorem lam_pow_sq (hσ : IsUnitaryInvolution σ) (x : UHo σ ι) (hx : IsLam hσ x) :
    x ^ (p ^ 2) = 1 := by
  obtain ⟨v, S, h, rfl⟩ := hx
  apply Subtype.ext
  rw [Subgroup.coe_pow]
  apply pow_prime_sq_eq_one_of_nilp (ι := ι ⊕ Unit ⊕ ι)
  show ((UHo.mat (lam σ hσ v S h) : Matrix _ _ F) - 1) ^ 3 = 0
  rw [lam_mat, blk3_low_sub_one, blk3_low_cube]

end pel

/-- `SL_ι(F) → UHo`, `a ↦ ℓ(a)`. -/
@[expose] noncomputable def leviOHom (hσ : IsUnitaryInvolution σ) :
    Matrix.SpecialLinearGroup ι F →* UHo σ ι where
  toFun a := leviO σ hσ (Matrix.SpecialLinearGroup.toGL a)
  map_one' := by
    rw [map_one]; exact leviO_one hσ
  map_mul' a b := by
    rw [map_mul]; exact (leviO_mul hσ _ _).symm

theorem weyl_prod (hσ : IsUnitaryInvolution σ) (i : ι) (a s : F)
    (hs : s + σ s + a * σ a = 0) (h0 : s ≠ 0) (h0' : σ s ≠ 0) :
    ∃ x y z : UHo σ ι, IsRho hσ x ∧ IsLam hσ y ∧ IsRho hσ z ∧
      UHo.mat (x * y * z) = plane3 i !![0, 0, s; 0, -σ s / s, 0; 1 / σ s, 0, 0] := by
  have hl : 1 / σ s + σ (1 / σ s) + σ (σ a / σ s) * (σ a / σ s) = 0 := by
    simp only [map_div₀, map_one, hσ.invol]
    field_simp
    linear_combination hs
  have hz : s + σ s + (a * σ s / s) * σ (a * σ s / s) = 0 := by
    simp only [map_div₀, map_mul, hσ.invol]
    have : a * σ s / s * (σ a * s / σ s) = a * σ a := by field_simp
    rw [this]; exact hs
  refine ⟨rhoP hσ i a s hs, lamP hσ i (σ a / σ s) (1 / σ s) hl, rhoP hσ i (a * σ s / s) s hz,
    ⟨_, _, _, rfl⟩, ⟨_, _, _, rfl⟩, ⟨_, _, _, rfl⟩, ?_⟩
  rw [UHo.mat_mul, UHo.mat_mul, rhoP_mat, lamP_mat, rhoP_mat, plane3_mul, plane3_mul]
  congr 1
  have := W3 a (σ a) s (σ s) hs h0 h0'
  simp only [map_div₀, hσ.invol, map_mul]
  exact this

theorem leviO_torus_prod (hσ : IsUnitaryInvolution σ) (i : ι) (δ : Fˣ) :
    ∃ x₁ x₂ x₃ x₄ x₅ x₆ : UHo σ ι, IsRho hσ x₁ ∧ IsLam hσ x₂ ∧ IsRho hσ x₃ ∧ IsRho hσ x₄ ∧
      IsLam hσ x₅ ∧ IsRho hσ x₆ ∧
      leviO σ hσ (torusUnit i δ) = (x₁ * x₂ * x₃) * (x₄ * x₅ * x₆) := by
  have hδ0 : (δ : F) ≠ 0 := δ.ne_zero
  have hδ0' : σ (δ : F) ≠ 0 := (map_ne_zero σ).2 hδ0
  obtain ⟨a, ha⟩ := exists_norm_neg_trace hσ (δ : F)
  obtain ⟨a2, ha2⟩ := exists_norm_neg_trace hσ (1 : F)
  obtain ⟨x₁, x₂, x₃, h1, h2, h3, hm1⟩ := weyl_prod hσ i a δ ha hδ0 hδ0'
  obtain ⟨x₄, x₅, x₆, h4, h5, h6, hm2⟩ := weyl_prod hσ i a2 1 ha2 one_ne_zero (by simp)
  refine ⟨x₁, x₂, x₃, x₄, x₅, x₆, h1, h2, h3, h4, h5, h6, ?_⟩
  apply UHo.ext_mat
  rw [leviO_mat, UHo.mat_mul, hm1, hm2, plane3_mul, leviOMat_torus hσ]
  congr 1
  ext x y
  fin_cases x <;> fin_cases y <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp

theorem uho_powWidth_of_rad {q w : ℕ} [Nonempty ι] (hσ : IsUnitaryInvolution σ)
    (hsl : PowWidthLE (Matrix.SpecialLinearGroup ι F) q 32)
    (hr : ∀ x : UHo σ ι, IsRho hσ x → IsPowProd q w x)
    (hl : ∀ x : UHo σ ι, IsLam hσ x → IsPowProd q w x) :
    PowWidthLE (UHo σ ι) q (32 + 9 * w) := by
  intro g
  obtain ⟨a, v₁, S₁, h₁, y, T, hT, v₂, S₂, h₂, rfl⟩ := bruhat_odd hσ g
  obtain ⟨i⟩ := ‹Nonempty ι›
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
  have h0 : IsPowProd q 32 (leviO σ hσ a₀) := by
    have := (hsl ⟨(a₀ : Matrix ι ι F), hdet₀⟩).map (leviOHom hσ)
    have e : leviOHom hσ ⟨(a₀ : Matrix ι ι F), hdet₀⟩ = leviO σ hσ a₀ := by
      show leviO σ hσ (Matrix.SpecialLinearGroup.toGL ⟨(a₀ : Matrix ι ι F), hdet₀⟩) = leviO σ hσ a₀
      exact leviO_congr hσ (Units.ext rfl)
    rwa [e] at this
  obtain ⟨x₁, x₂, x₃, x₄, x₅, x₆, k1, k2, k3, k4, k5, k6, hT'⟩ := leviO_torus_prod hσ i δ
  rw [hfac, hT']
  have p1 := hr _ k1
  have p2 := hl _ k2
  have p3 := hr _ k3
  have p4 := hr _ k4
  have p5 := hl _ k5
  have p6 := hr _ k6
  have q1 := hr _ (⟨v₁, S₁, h₁, rfl⟩ : IsRho hσ (rho σ hσ v₁ S₁ h₁))
  have q2 := hl _ (⟨y, T, hT, rfl⟩ : IsLam hσ (lam σ hσ y T hT))
  have q3 := hr _ (⟨v₂, S₂, h₂, rfl⟩ : IsRho hσ (rho σ hσ v₂ S₂ h₂))
  have := ((((h0.mul (((p1.mul p2).mul p3).mul ((p4.mul p5).mul p6))).mul q1).mul q2).mul q3)
  exact this.mono (by omega)

end NikolovSegal.PowerWidth
