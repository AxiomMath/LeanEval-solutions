module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.Reduced

set_option maxSynthPendingDepth 3

/-!
# Generic input for L3 (`SheafModel.isReducedMember_iff_charts`)

* `geometricallyReduced_iff_isReduced`: over a perfect field, a scheme over `Spec κ` is
  geometrically reduced iff reduced.
* `isReduced_subscheme_iff_of_cover`: the closed subscheme of an ideal sheaf is reduced iff the
  rings `Γ(X, U)/I(U)` of affine opens `U` covering `X` are reduced.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace KLOS

/-- Over a perfect field, geometrically reduced is equivalent to reduced. -/
theorem geometricallyReduced_iff_isReduced {κ : Type u} [Field κ] [PerfectField κ] {Z : Scheme.{u}}
    (f : Z ⟶ Spec (.of κ)) : GeometricallyReduced f ↔ IsReduced Z := by
  refine ⟨fun h => ?_, fun h => geometricallyReduced_of_isReduced f⟩
  exact GeometricallyReduced.geometrically_isReduced (f := f) (𝟙 _) (𝟙 Z) f
    (IsPullback.of_id_fst)

/-- The closed subscheme of an ideal sheaf is reduced iff the rings `Γ(X, U)/I(U)` are reduced
for affine opens `U` in a family covering `X`. -/
theorem isReduced_subscheme_iff_of_cover {X : Scheme.{u}} (I : X.IdealSheafData)
    (𝒞 : Set X.affineOpens) (hcov : ∀ x : X, ∃ U ∈ 𝒞, x ∈ (U : X.Opens)) :
    IsReduced I.subscheme ↔ ∀ U ∈ 𝒞, _root_.IsReduced (Γ(X, U) ⧸ I.ideal U) := by
  have hopen : ∀ U : X.affineOpens, IsOpenImmersion (I.subschemeCover.f U) := fun U =>
    I.subschemeCover.openCover.map_prop U
  constructor
  · intro h U _
    haveI := hopen U
    haveI := isReduced_of_isOpenImmersion (I.subschemeCover.f U)
    exact (affine_isReduced_iff (I.subschemeCover.X U)).1 this
  · intro h
    haveI : ∀ z : I.subscheme, _root_.IsReduced (I.subscheme.presheaf.stalk z) := fun z => by
      obtain ⟨U, hU𝒞, hzU⟩ := hcov (I.subschemeι z)
      haveI := hopen U
      haveI : _root_.IsReduced (I.subschemeCover.X U) := h U hU𝒞
      haveI : IsReduced (Spec (I.subschemeCover.X U)) := inferInstance
      have hz : z ∈ (I.subschemeCover.f U).opensRange := by
        rw [I.opensRange_subschemeCover_map]; exact hzU
      obtain ⟨y, rfl⟩ := hz
      exact isReduced_of_injective ((I.subschemeCover.f U).stalkMap y).hom
        (ConcreteCategory.bijective_of_isIso ((I.subschemeCover.f U).stalkMap y)).1
    exact isReduced_of_isReduced_stalk _

end KLOS

end
