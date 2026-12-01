module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.SmoothCI.Prop.Global
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.SmoothCI.Serre

set_option maxSynthPendingDepth 3

/-!
# `(R₁)` is local and isomorphism invariant, and its ring version

* `KLOS.Bertini.SmoothCI.R1.isR1_of_isOpenImmersion`: `(R₁)` passes to the source of an open immersion.
* `KLOS.Bertini.SmoothCI.R1.ringProp_isR1_iff`: for `Spec A`, `(R₁)` is the ring-theoretic
  condition `∀ p prime, ht p ≤ 1 → A_p regular`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace KLOS.Bertini.SmoothCI.R1

/-- `(R₁)` at a point can be read through any morphism that is an isomorphism on stalks. -/
theorem isR1_at_iff_of_stalkMap {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) [IsIso (f.stalkMap x)] :
    (ringKrullDim (X.presheaf.stalk x) ≤ 1 → IsRegularLocalRing (X.presheaf.stalk x)) ↔
      (ringKrullDim (Y.presheaf.stalk (f x)) ≤ 1 → IsRegularLocalRing (Y.presheaf.stalk (f x))) := by
  let e : X.presheaf.stalk x ≃+* Y.presheaf.stalk (f x) :=
    (asIso (f.stalkMap x)).commRingCatIsoToRingEquiv.symm
  constructor
  · intro h hd
    have := h ((ringKrullDim_eq_of_ringEquiv e).trans_le hd)
    exact IsRegularLocalRing.of_ringEquiv e
  · intro h hd
    have := h ((ringKrullDim_eq_of_ringEquiv e).symm.trans_le hd)
    exact IsRegularLocalRing.of_ringEquiv e.symm

theorem isR1_at_iff_of_isOpenImmersion {X Y : Scheme.{u}} (f : Y ⟶ X) [IsOpenImmersion f] (y : Y) :
    (ringKrullDim (Y.presheaf.stalk y) ≤ 1 → IsRegularLocalRing (Y.presheaf.stalk y)) ↔
      (ringKrullDim (X.presheaf.stalk (f y)) ≤ 1 → IsRegularLocalRing (X.presheaf.stalk (f y))) :=
  isR1_at_iff_of_stalkMap f y

theorem isR1_of_isOpenImmersion {X Y : Scheme.{u}} (f : Y ⟶ X) [IsOpenImmersion f]
    (hX : Bertini.IsR1 X) : Bertini.IsR1 Y :=
  fun y => (isR1_at_iff_of_stalkMap f y).mpr (hX (f y))

theorem isR1_of_iso {X Y : Scheme.{u}} (e : X ≅ Y) (hX : Bertini.IsR1 X) : Bertini.IsR1 Y :=
  isR1_of_isOpenImmersion e.inv hX

theorem isR1_of_cover {Y : Scheme.{u}}
    (h : ∀ y : Y, ∃ U : Y.Opens, y ∈ U ∧ Bertini.IsR1 U.toScheme) : Bertini.IsR1 Y := by
  intro y
  obtain ⟨U, hyU, hU⟩ := h y
  exact (isR1_at_iff_of_isOpenImmersion U.ι (⟨y, hyU⟩ : U.toScheme)).mp (hU ⟨y, hyU⟩)

end KLOS.Bertini.SmoothCI.R1

end
