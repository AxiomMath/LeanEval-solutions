module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Jouanolou.Pencil
public import StacksFrontier.AlgebraicGeometry.ProjectiveFromSections.Ratio
public import StacksFrontier.AlgebraicGeometry.AmpleAffineAvoidance.Basic
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeNonvanishingLocus

set_option maxSynthPendingDepth 3

/-!
# Ratios of sections of a line bundle

The zero locus `Z(s)` of a global section `s` of an invertible module is closed, and the calculus
of *ratios* `IsRatio σ σ₁ p` (meaning `σ₁ = p • σ` on some open containing the generic point,
with `p` in the function field): ratios are compatible with sums, differences, scalar multiples and
quotients, unique when `σ` does not vanish at the generic point, and detect non-vanishing.

## Main results
* `KLOS.Bertini.Jouanolou.Ratio.mem_zeroLocus_iff`, `isClosed_zeroLocus` : description and
  closedness of `Z(s)`.
* `KLOS.Bertini.Jouanolou.Ratio.isRatio_self`, `isRatio_zero`, `isRatio_add`, `isRatio_sub`,
  `isRatio_smul_scalar`, `isRatio_smul`, `isRatio_div` : the calculus of ratios.
* `KLOS.Bertini.Jouanolou.Ratio.isRatio_unique` : uniqueness of the ratio.
* `KLOS.Bertini.Jouanolou.Ratio.notMem_zeroLocus_of_isRatio` : a nonzero ratio does not vanish at
  the generic point.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Stacks.Chow Stacks.Ample CategoryTheory.Limits
open Stacks.ProjectiveFromSections

universe u

namespace KLOS.Bertini.Jouanolou.Ratio

variable {X : Scheme.{u}} {L : X.Modules} [IsInvertibleModule X L]

theorem mem_zeroLocus_iff (s : Γ(L, ⊤)) (x : X) :
    x ∈ zeroLocus L s ↔ x ∉ nvOpen L s := by
  haveI : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L :=
    ‹IsInvertibleModule X L›
  unfold zeroLocus
  rw [zeroSchemeOfSection_eq_zeroScheme]
  have := mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme L s x
  have h2 : x ∈ nvOpen L s ↔ x ∈ nonvanishingLocus L s := Iff.rfl
  rw [h2, this, not_not]
  exact Iff.rfl

theorem isClosed_zeroLocus (s : Γ(L, ⊤)) : IsClosed (zeroLocus L s) :=
  (zeroSchemeOfSection X L s).support.isClosed

section Calculus

variable [IrreducibleSpace X]

theorem restrict_ratio {U₁ U : X.Opens} (h : U ≤ U₁) {g : Γ(X, U₁)} {σ σ₁ : Γ(L, ⊤)}
    (e : g • resT U₁ σ = resT U₁ σ₁) : resO h g • resT U σ = resT U σ₁ := by
  have := congrArg (resM h) e
  rwa [resM_smul, resM_resT, resM_resT] at this

theorem germ_resO {U₁ U : X.Opens} (h : U ≤ U₁) (g : Γ(X, U₁)) (hU : genericPoint X ∈ U) :
    X.presheaf.germ U (genericPoint X) hU (resO h g) =
      X.presheaf.germ U₁ (genericPoint X) (h hU) g :=
  X.presheaf.germ_res_apply (homOfLE h) _ hU g

theorem isRatio_self (σ : Γ(L, ⊤)) : IsRatio σ σ (1 : X.functionField) :=
  ⟨⊤, trivial, 1, by simp, map_one _⟩

theorem isRatio_zero (σ : Γ(L, ⊤)) : IsRatio σ (0 : Γ(L, ⊤)) (0 : X.functionField) :=
  ⟨⊤, trivial, 0, by simp, map_zero _⟩

theorem isRatio_sub {σ σ₁ σ₂ : Γ(L, ⊤)} {p q : X.functionField}
    (h₁ : IsRatio σ σ₁ p) (h₂ : IsRatio σ σ₂ q) : IsRatio σ (σ₁ - σ₂) (p - q) := by
  obtain ⟨U₁, hU₁, g₁, e₁, r₁⟩ := h₁
  obtain ⟨U₂, hU₂, g₂, e₂, r₂⟩ := h₂
  have hU : genericPoint X ∈ U₁ ⊓ U₂ := ⟨hU₁, hU₂⟩
  refine ⟨U₁ ⊓ U₂, hU, resO inf_le_left g₁ - resO inf_le_right g₂, ?_, ?_⟩
  · have a := restrict_ratio (inf_le_left : U₁ ⊓ U₂ ≤ U₁) e₁
    have b := restrict_ratio (inf_le_right : U₁ ⊓ U₂ ≤ U₂) e₂
    rw [sub_smul, a, b, map_sub]
  · rw [map_sub, germ_resO, germ_resO, r₁, r₂]

theorem isRatio_add {σ σ₁ σ₂ : Γ(L, ⊤)} {p q : X.functionField}
    (h₁ : IsRatio σ σ₁ p) (h₂ : IsRatio σ σ₂ q) : IsRatio σ (σ₁ + σ₂) (p + q) := by
  obtain ⟨U₁, hU₁, g₁, e₁, r₁⟩ := h₁
  obtain ⟨U₂, hU₂, g₂, e₂, r₂⟩ := h₂
  have hU : genericPoint X ∈ U₁ ⊓ U₂ := ⟨hU₁, hU₂⟩
  refine ⟨U₁ ⊓ U₂, hU, resO inf_le_left g₁ + resO inf_le_right g₂, ?_, ?_⟩
  · have a := restrict_ratio (inf_le_left : U₁ ⊓ U₂ ≤ U₁) e₁
    have b := restrict_ratio (inf_le_right : U₁ ⊓ U₂ ≤ U₂) e₂
    rw [add_smul, a, b, map_add]
  · rw [map_add, germ_resO, germ_resO, r₁, r₂]

theorem isRatio_smul_scalar {σ σ₁ : Γ(L, ⊤)} {p : X.functionField} (a : Γ(X, ⊤))
    (h : IsRatio σ σ₁ p) :
    IsRatio σ (a • σ₁) (X.presheaf.germ ⊤ (genericPoint X) trivial a * p) := by
  obtain ⟨U₁, hU₁, g₁, e₁, r₁⟩ := h
  refine ⟨U₁, hU₁, resO le_top a * g₁, ?_, ?_⟩
  · rw [mul_smul, e₁]
    have := resM_smul (L := L) (le_top : U₁ ≤ ⊤) a σ₁
    exact this.symm
  · rw [map_mul, germ_resO, r₁]

variable {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

theorem isRatio_smul (V : LinSys f L) (c : k) {σ : Γ(L, ⊤)} {σ₁ : V} {p : X.functionField}
    (h : IsRatio σ (sec σ₁) p) : letI := KLOS.functionFieldAlgebra f
      IsRatio σ (sec (c • σ₁)) (algebraMap k X.functionField c * p) := by
  have := isRatio_smul_scalar (Stacks.Bertini.baseRingHom k f c) h
  exact this

theorem isRatio_unique {σ σ₁ : Γ(L, ⊤)} {p q : X.functionField}
    (hσ : genericPoint X ∉ zeroLocus L σ) (hp : IsRatio σ σ₁ p) (hq : IsRatio σ σ₁ q) :
    p = q := by
  rw [mem_zeroLocus_iff, not_not] at hσ
  obtain ⟨U, hU, g, e, r⟩ := hp
  obtain ⟨U', hU', g', e', r'⟩ := hq
  have hW : genericPoint X ∈ U ⊓ U' ⊓ nvOpen L σ := ⟨⟨hU, hU'⟩, hσ⟩
  have h1 : U ⊓ U' ⊓ nvOpen L σ ≤ U := inf_le_left.trans inf_le_left
  have h2 : U ⊓ U' ⊓ nvOpen L σ ≤ U' := inf_le_left.trans inf_le_right
  have a := restrict_ratio h1 e
  have b := restrict_ratio h2 e'
  have : resO h1 g = resO h2 g' :=
    eq_of_smul_eq_smul σ inf_le_right (a.trans b.symm)
  rw [← r, ← r', ← germ_resO h1 g hW, ← germ_resO h2 g' hW, this]

theorem notMem_zeroLocus_of_isRatio [IsIntegral X] {σ σ₁ : Γ(L, ⊤)} {p : X.functionField}
    (hσ : genericPoint X ∉ zeroLocus L σ) (h : IsRatio σ σ₁ p) (hp : p ≠ 0) :
    genericPoint X ∉ zeroLocus L σ₁ := by
  rw [mem_zeroLocus_iff, not_not] at hσ ⊢
  obtain ⟨U, hU, g, e, r⟩ := h
  have hW : genericPoint X ∈ U ⊓ nvOpen L σ := ⟨hU, hσ⟩
  have h1 : U ⊓ nvOpen L σ ≤ U := inf_le_left
  have a := restrict_ratio h1 e
  have := (Stacks.AmpleAffineAvoidance.mem_nonvanishingLocus_iff_isUnit_of_smul
    (M := L) (a := σ) (t := σ₁) (U := U ⊓ nvOpen L σ) inf_le_right (f := resO h1 g) a.symm hW).mpr
  refine this ?_
  rw [germ_resO h1 g hW]
  show IsUnit (X.presheaf.germ U (genericPoint X) _ g)
  rw [r]
  exact hp.isUnit

theorem isRatio_div [IsIntegral X] {σ σ₁ σ₂ : Γ(L, ⊤)} {p q : X.functionField}
    (h₁ : IsRatio σ σ₁ p) (h₂ : IsRatio σ σ₂ q) (hp : p ≠ 0) : IsRatio σ₁ σ₂ (q / p) := by
  obtain ⟨U₁, hU₁, g₁, e₁, r₁⟩ := h₁
  obtain ⟨U₂, hU₂, g₂, e₂, r₂⟩ := h₂
  have hunit : IsUnit (X.presheaf.germ U₁ (genericPoint X) hU₁ g₁) := by
    rw [r₁]; exact hp.isUnit
  have hb : genericPoint X ∈ X.basicOpen g₁ := (X.mem_basicOpen g₁ _ hU₁).mpr hunit
  have hle : X.basicOpen g₁ ≤ U₁ := X.basicOpen_le g₁
  let W : X.Opens := X.basicOpen g₁ ⊓ U₂
  have hW : genericPoint X ∈ W := ⟨hb, hU₂⟩
  have hWb : W ≤ X.basicOpen g₁ := inf_le_left
  have hW1 : W ≤ U₁ := hWb.trans hle
  have hW2 : W ≤ U₂ := inf_le_right
  have hu : IsUnit (resO hW1 g₁) := by
    have := (X.toRingedSpace.isUnit_res_basicOpen g₁).map (X.presheaf.map (homOfLE hWb).op).hom
    convert this using 1
    exact (X.presheaf.map_comp_apply _ _ _)
  obtain ⟨u, hu'⟩ := hu
  have a := restrict_ratio hW1 e₁
  have b := restrict_ratio hW2 e₂
  refine ⟨W, hW, resO hW2 g₂ * ↑u⁻¹, ?_, ?_⟩
  · change (resO hW2 g₂ * ↑u⁻¹) • resT W σ₁ = resT W σ₂
    rw [← a, ← hu', smul_smul, mul_assoc, Units.inv_mul, mul_one, b]
  · have hp' : X.presheaf.germ W (genericPoint X) hW (↑u : Γ(X, W)) = p := by
      rw [hu', germ_resO hW1 g₁ hW, r₁]
    have hinv : X.presheaf.germ W (genericPoint X) hW (↑u⁻¹ : Γ(X, W)) = p⁻¹ := by
      refine eq_inv_of_mul_eq_one_right ?_
      rw [← hp', ← map_mul, Units.mul_inv, map_one]
    rw [map_mul, germ_resO hW2 g₂ hW, hinv, r₂, div_eq_mul_inv]

end Calculus

end KLOS.Bertini.Jouanolou.Ratio
end
