module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.PowerWidth.Lie.Generic
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.Om.Stated
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.O.SmallLevi
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.O.Levi

/-!
# Orthogonal groups `Ω` in the uniform model: the width core (node `pw-lie-o`, helper `Core`)

Model of `Width/Om/Setup.lean`: `OmG m M₀ ≤ GL (OI m κ) K`.  For `m ≥ 3`, `K` finite:
* every radical element `r ∈ Rp ∪ Rm` is `d(ℓ) · (r' d(ℓ)⁻¹ r'⁻¹)` with `ℓ ∈ SL_m(K)`
  (`om_radical_plus/minus`, `om_singer`), so is a product of two conjugates of `d(SL_m)`-elements:
  width `2 w` if `SL_m(K)` has width `w`;
* `ω = u l r u'` (`om_bruhat`) and `l = d(a₀) u₁u₂u₃u₄u₅` (`oslv_odd/plus/minus`, no field-size
  hypothesis): `ω` is a product of 8 radical elements and one `d(a₀)`.
Total width `8 · 2 · 32 + 32 = 544`.
-/

public section

namespace NikolovSegal.PowerWidth.OmPow

open Matrix NikolovSegal.Quasisimple.Width.Om NikolovSegal.Quasisimple.LargeField.O

variable {K : Type} [Field K] [Finite K] {m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The Levi `d(SL_m)` as a homomorphism into `Ω`. -/
@[expose] noncomputable def dOm (M₀ : Matrix κ κ K) (hm : 3 ≤ m) :
    Matrix.SpecialLinearGroup (Fin m) K →* OmG m M₀ :=
  (dSL m κ K).codRestrict _ (dSL_mem_OmG M₀ hm)

theorem dOm_apply (M₀ : Matrix κ κ K) (hm : 3 ≤ m) (a : Matrix.SpecialLinearGroup (Fin m) K) :
    ((dOm M₀ hm a : OmG m M₀) : GL (OI m κ) K) = dSL m κ K a := rfl

theorem dSL_eq_dMat' (a : GL (Fin m) K) (h : (a : Matrix (Fin m) (Fin m) K).det = 1) :
    dSL m κ K ⟨(a : Matrix (Fin m) (Fin m) K), h⟩ = dMat m κ a := by
  have h1 : Matrix.SpecialLinearGroup.toGL (⟨(a : Matrix (Fin m) (Fin m) K), h⟩ :
      Matrix.SpecialLinearGroup (Fin m) K) = a := Units.ext rfl
  show dL (Matrix.SpecialLinearGroup.toGL _) = _
  rw [h1]
  apply Units.ext; rfl

/-- `d(a)` for `a ∈ SL_m` is a product of 32 `q`-th powers in `Ω`. -/
theorem pow_dMat (q : ℕ) (M₀ : Matrix κ κ K) (hm : 3 ≤ m)
    (hSL : PowWidthLE (Matrix.SpecialLinearGroup (Fin m) K) q 32) (a : GL (Fin m) K)
    (hdet : (a : Matrix (Fin m) (Fin m) K).det = 1) :
    ∃ h : dMat m κ a ∈ OmG m M₀, IsPowProd q 32 (⟨dMat m κ a, h⟩ : OmG m M₀) := by
  have e : dSL m κ K ⟨(a : Matrix (Fin m) (Fin m) K), hdet⟩ = dMat m κ a := dSL_eq_dMat' a hdet
  refine ⟨e ▸ dSL_mem_OmG M₀ hm _, ?_⟩
  have := (hSL ⟨(a : Matrix (Fin m) (Fin m) K), hdet⟩).map (dOm M₀ hm)
  have e2 : dOm M₀ hm ⟨(a : Matrix (Fin m) (Fin m) K), hdet⟩ =
      (⟨dMat m κ a, e ▸ dSL_mem_OmG M₀ hm _⟩ : OmG m M₀) := Subtype.ext e
  rwa [e2] at this

theorem pow_two_conj {G : Type*} [Group G] {q : ℕ} {l r l' : G}
    (hl : IsPowProd q 32 l) (hr : r = l * l' * l⁻¹ * l'⁻¹) : IsPowProd q 64 r := by
  have h2 : IsPowProd q 32 (l' * l⁻¹ * l'⁻¹) := hl.inv.conj l'
  have := hl.mul h2
  rw [hr]
  simpa [mul_assoc] using this

/-- A radical element of `R⁺` is a product of 64 `q`-th powers, given width 32 of `SL_m(K)`. -/
theorem rad_Rp_pow (q : ℕ) (M₀ : Matrix κ κ K) (hm : 3 ≤ m)
    (hSL : PowWidthLE (Matrix.SpecialLinearGroup (Fin m) K) q 32) {r : GL (OI m κ) K}
    (hr : r ∈ Rp m M₀) : ∃ h : r ∈ OmG m M₀, IsPowProd q 64 (⟨r, h⟩ : OmG m M₀) := by
  obtain ⟨a, hdet, h1, h2⟩ := om_singer (K := K) hm
  obtain ⟨hmem, -⟩ := om_Rp_isCommProd M₀ hm hr
  obtain ⟨r', hr', hrr⟩ := om_radical_plus M₀ h1 h2 r hr
  obtain ⟨hmem', -⟩ := om_Rp_isCommProd M₀ hm hr'
  obtain ⟨hd, hpd⟩ := pow_dMat q M₀ hm hSL a hdet
  refine ⟨hmem, pow_two_conj (l := (⟨dMat m κ a, hd⟩ : OmG m M₀)) (l' := ⟨r', hmem'⟩) hpd ?_⟩
  apply Subtype.ext
  simpa using hrr

theorem rad_Rm_pow (q : ℕ) (M₀ : Matrix κ κ K) (hm : 3 ≤ m)
    (hSL : PowWidthLE (Matrix.SpecialLinearGroup (Fin m) K) q 32) {r : GL (OI m κ) K}
    (hr : r ∈ Rm m M₀) : ∃ h : r ∈ OmG m M₀, IsPowProd q 64 (⟨r, h⟩ : OmG m M₀) := by
  obtain ⟨a, hdet, h1, h2⟩ := om_singer (K := K) hm
  have hdetc : ((glT a : GL (Fin m) K) : Matrix (Fin m) (Fin m) K).det = 1 := by
    show (a : Matrix (Fin m) (Fin m) K)ᵀ.det = 1
    rw [Matrix.det_transpose, hdet]
  obtain ⟨hmem, -⟩ := om_Rm_isCommProd M₀ hm hr
  obtain ⟨r', hr', hrr⟩ := om_radical_minus M₀ (c := glT a) (by simpa [glT] using h1)
    (by simpa [glT] using h2) r hr
  obtain ⟨hmem', -⟩ := om_Rm_isCommProd M₀ hm hr'
  obtain ⟨hd, hpd⟩ := pow_dMat q M₀ hm hSL (glT a) hdetc
  refine ⟨hmem, pow_two_conj (l := (⟨dMat m κ (glT a), hd⟩ : OmG m M₀)) (l' := ⟨r', hmem'⟩) hpd ?_⟩
  apply Subtype.ext
  simpa using hrr

/-- **Core.** `Ω` has `q`-power width `≤ 544`, given width 32 of `SL_m(K)` and the small Levi lemma
(`oslv_*`) for `M₀`. -/
theorem om_powWidth_core (q : ℕ) (M₀ : Matrix κ κ K) (hnd : (M₀ + M₀ᵀ).det ≠ 0)
    (hκ : Nonempty κ) (hm : 3 ≤ m)
    (hSL : PowWidthLE (Matrix.SpecialLinearGroup (Fin m) K) q 32)
    (hlevi : ∀ l ∈ Lg m M₀, l ∈ OmG m M₀ →
      ∃ a₀ : GL (Fin m) K, (a₀ : Matrix (Fin m) (Fin m) K).det = 1 ∧
        ∃ u₁ ∈ Rp m M₀, ∃ u₂ ∈ Rm m M₀, ∃ u₃ ∈ Rp m M₀, ∃ u₄ ∈ Rm m M₀, ∃ u₅ ∈ Rp m M₀,
          l = dMat m κ a₀ * (u₁ * u₂ * u₃ * u₄ * u₅)) :
    PowWidthLE (OmG m M₀) q 544 := by
  intro ⟨ω, hω⟩
  obtain ⟨u, hu, l, hl, r, hr, u', hu', hωe⟩ := om_bruhat M₀ hnd hκ (OmG_le_OG M₀ hω)
  obtain ⟨huΩ, hup⟩ := rad_Rp_pow q M₀ hm hSL hu
  obtain ⟨hrΩ, hrp⟩ := rad_Rm_pow q M₀ hm hSL hr
  obtain ⟨hu'Ω, hu'p⟩ := rad_Rp_pow q M₀ hm hSL hu'
  have hlΩ : l ∈ OmG m M₀ := by
    have : l = u⁻¹ * ω * u'⁻¹ * r⁻¹ := by rw [hωe]; group
    rw [this]
    exact (OmG m M₀).mul_mem ((OmG m M₀).mul_mem ((OmG m M₀).mul_mem ((OmG m M₀).inv_mem huΩ) hω)
      ((OmG m M₀).inv_mem hu'Ω)) ((OmG m M₀).inv_mem hrΩ)
  obtain ⟨a₀, hdet, u₁, h₁, u₂, h₂, u₃, h₃, u₄, h₄, u₅, h₅, hle⟩ := hlevi l hl hlΩ
  obtain ⟨h1Ω, h1p⟩ := rad_Rp_pow q M₀ hm hSL h₁
  obtain ⟨h2Ω, h2p⟩ := rad_Rm_pow q M₀ hm hSL h₂
  obtain ⟨h3Ω, h3p⟩ := rad_Rp_pow q M₀ hm hSL h₃
  obtain ⟨h4Ω, h4p⟩ := rad_Rm_pow q M₀ hm hSL h₄
  obtain ⟨h5Ω, h5p⟩ := rad_Rp_pow q M₀ hm hSL h₅
  obtain ⟨hdΩ, hdp⟩ := pow_dMat q M₀ hm hSL a₀ hdet
  have e : (⟨ω, hω⟩ : OmG m M₀) = ⟨u, huΩ⟩ * (⟨dMat m κ a₀, hdΩ⟩ * (⟨u₁, h1Ω⟩ * ⟨u₂, h2Ω⟩ *
      ⟨u₃, h3Ω⟩ * ⟨u₄, h4Ω⟩ * ⟨u₅, h5Ω⟩)) * ⟨r, hrΩ⟩ * ⟨u', hu'Ω⟩ := by
    apply Subtype.ext
    simp only [Subgroup.coe_mul]
    rw [hωe, hle]
  rw [e]
  have := (((hup.mul (hdp.mul ((((h1p.mul h2p).mul h3p).mul h4p).mul h5p))).mul hrp).mul hu'p)
  exact this.mono (by norm_num)

end NikolovSegal.PowerWidth.OmPow
