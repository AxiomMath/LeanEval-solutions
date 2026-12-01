module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.SplitProofs.Defs

set_option maxSynthPendingDepth 3

/-!
# `appLE` on basic opens is the localized map (glue)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS

namespace Split

/-- For `V ≤ π⁻¹U` affine opens, `h ∈ Γ(X,U)`: on the basic opens `D(h)` and `D(π^# h)` the map
`appLE` is the localization of `appLE U V`. -/
theorem appLE_basicOpen {X Y : Scheme.{u}} (π : Y ⟶ X) {U : X.Opens} (hU : IsAffineOpen U)
    {V : Y.Opens} (hV : IsAffineOpen V) (e : V ≤ π ⁻¹ᵁ U) (h : Γ(X, U)) (V' : Y.Opens)
    (hV' : Y.basicOpen (π.appLE U V e h) = V') (hVV : V' ≤ V) :
    ∃ e' : V' ≤ π ⁻¹ᵁ X.basicOpen h,
    letI : Algebra Γ(X, U) Γ(X, X.basicOpen h) :=
      (X.presheaf.map (homOfLE (X.basicOpen_le h)).op).hom.toAlgebra
    letI : Algebra Γ(Y, V) Γ(Y, V') :=
      (Y.presheaf.map (homOfLE hVV).op).hom.toAlgebra
    letI : Algebra Γ(X, U) Γ(Y, V) := (π.appLE U V e).hom.toAlgebra
    IsLocalization.Away h Γ(X, X.basicOpen h) ∧
    IsLocalization.Away (algebraMap Γ(X, U) Γ(Y, V) h) Γ(Y, V') ∧
    (π.appLE (X.basicOpen h) V' e').hom.comp
      (algebraMap Γ(X, U) Γ(X, X.basicOpen h)) =
    (algebraMap Γ(Y, V) Γ(Y, V')).comp (algebraMap Γ(X, U) Γ(Y, V)) := by
  have hs_eq : π.appLE U V e h = Y.presheaf.map (homOfLE e).op (π.app U h) := rfl
  have hb : Y.basicOpen (π.appLE U V e h) = V ⊓ π ⁻¹ᵁ X.basicOpen h := by
    rw [hs_eq, Scheme.basicOpen_res, Scheme.preimage_basicOpen]
  subst hV'
  have e' : Y.basicOpen (π.appLE U V e h) ≤ π ⁻¹ᵁ X.basicOpen h := by
    rw [hb]; exact inf_le_right
  refine ⟨e', hU.isLocalization_basicOpen h, hV.isLocalization_basicOpen _, ?_⟩
  have h1 := Scheme.Hom.map_appLE π e' (homOfLE (X.basicOpen_le h)).op
  have h2 := Scheme.Hom.appLE_map π e (homOfLE hVV).op
  ext a
  have h1a := congrArg (fun f => f.hom a) h1
  have h2a := congrArg (fun f => f.hom a) h2
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h1a h2a
  change (π.appLE (X.basicOpen h) (Y.basicOpen (π.appLE U V e h)) e').hom
      (X.presheaf.map (homOfLE (X.basicOpen_le h)).op a) =
    Y.presheaf.map (homOfLE hVV).op (π.appLE U V e a)
  rw [h1a, ← h2a]

/-- The pair version: for `V = π⁻¹U`, the preimage of `D(h)` is again affine, equal to the basic
open of `π^# h`, and the localization data hold. -/
theorem step_models {X Y : Scheme.{u}} (π : Y ⟶ X) {U : X.Opens} (hU : IsAffineOpen U)
    (hV : IsAffineOpen (π ⁻¹ᵁ U)) (h : Γ(X, U)) :
    IsAffineOpen (π ⁻¹ᵁ X.basicOpen h) ∧
    ∃ hVV : π ⁻¹ᵁ X.basicOpen h ≤ π ⁻¹ᵁ U,
    letI : Algebra Γ(X, U) Γ(X, X.basicOpen h) :=
      (X.presheaf.map (homOfLE (X.basicOpen_le h)).op).hom.toAlgebra
    letI : Algebra Γ(Y, π ⁻¹ᵁ U) Γ(Y, π ⁻¹ᵁ X.basicOpen h) :=
      (Y.presheaf.map (homOfLE hVV).op).hom.toAlgebra
    letI : Algebra Γ(X, U) Γ(Y, π ⁻¹ᵁ U) := (π.appLE U (π ⁻¹ᵁ U) le_rfl).hom.toAlgebra
    IsLocalization.Away h Γ(X, X.basicOpen h) ∧
    IsLocalization.Away (algebraMap Γ(X, U) Γ(Y, π ⁻¹ᵁ U) h) Γ(Y, π ⁻¹ᵁ X.basicOpen h) ∧
    (π.appLE (X.basicOpen h) (π ⁻¹ᵁ X.basicOpen h) le_rfl).hom.comp
      (algebraMap Γ(X, U) Γ(X, X.basicOpen h)) =
    (algebraMap Γ(Y, π ⁻¹ᵁ U) Γ(Y, π ⁻¹ᵁ X.basicOpen h)).comp
      (algebraMap Γ(X, U) Γ(Y, π ⁻¹ᵁ U)) := by
  have hVV : π ⁻¹ᵁ X.basicOpen h ≤ π ⁻¹ᵁ U := fun y hy => by
    have : π y ∈ X.basicOpen h := hy
    exact X.basicOpen_le h this
  have hb : Y.basicOpen (π.appLE U (π ⁻¹ᵁ U) le_rfl h) = π ⁻¹ᵁ X.basicOpen h := by
    rw [Scheme.Hom.appLE_eq_app, Scheme.preimage_basicOpen]
  have haff : IsAffineOpen (π ⁻¹ᵁ X.basicOpen h) := by
    rw [← hb]; exact hV.basicOpen _
  obtain ⟨e', h1, h2, h3⟩ := appLE_basicOpen π hU hV le_rfl h _ hb hVV
  exact ⟨haff, hVV, h1, h2, h3⟩

end Split

end KLOS

end
