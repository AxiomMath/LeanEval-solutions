module

public import StacksFrontier.AlgebraicGeometry.PicardScheme.CurvePicard.Jacobian
public import StacksFrontier.AlgebraicGeometry.PicardScheme.CurvePicard.JacobianPointGroup
public import StacksFrontier.AlgebraicGeometry.PicardScheme.CurvePicard.DegreeZeroAbelianVariety
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Curves.RootsOfUnityAffineCurvePicardScheme
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Jacobian.PicardZeroProper
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Jacobian.PicardRepresentable

set_option maxSynthPendingDepth 3

/-!
# The Jacobian of a pointed curve over an arbitrary field (shared lemma)

Shared by the nodes `JAC` (`Weak/Jacobian.lean`, `exists_abelianVariety_pic0`) and `J-model`
(`Height/Jacobian.lean`, `exists_abelianVariety_model`).

Skeleton: StacksDraft proves `Stacks.PicardFunctor.isAbelianVariety_picardDegreeZero` (any field `k`)
from the Picard functor being representable and `Pic⁰` being proper, smooth and integral, and
`jacobianPointsAddEquiv : J(k) ≃+ Pic⁰(X)` (any field).  The inputs over a non-closed field are
the two lemmas below (formerly `EXTERNAL` leaves; no `sorry` remains in this file).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory Stacks.PicardFunctor
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.MordellWeil.Jacobian

variable {L : Type u} [Field L] (B : BigFppfSite.{u}) {X : Scheme.{u}} (hX : B.Contains X)
  (hk : B.Contains (Spec (.of L))) (fb : B.obj hX ⟶ B.obj hk)
  [IsCurve L (B.inclusion.map fb)] [GeometricallyIrreducible (B.inclusion.map fb)]
  [Smooth (B.inclusion.map fb)] [IsProper (B.inclusion.map fb)]
  [IsProjectiveVariety L (B.inclusion.map fb)]
  (σ : Spec (.of L) ⟶ X) (hσ : σ ≫ B.inclusion.map fb = 𝟙 _)

/-- (**EXTERNAL**, Stacks 0B9Z over a non-closed field) the Picard functor of a pointed smooth
projective geometrically irreducible curve over an arbitrary field `L` is representable.
Intended proof: `Pic_{C/L}` is an fppf sheaf and its base change to `L^sep` is representable by
`isRepresentable_picardFunctor_of_isSepClosed`; effectivity of the Galois descent datum
holds since `Pic_{C_{L^sep}}` is a disjoint union of quasi-projective schemes (Stacks 0BF7),
`Pic^d` being ample-line-bundle-polarized by the theta divisor `O(dσ)`.  Alternatively
`Pic^g = Hilb^g/…` by the Abel map and the Hilbert scheme `Hilb^g_{C/L}` of the curve is
representable over any field (`exists_hilbertScheme`). -/
theorem isRepresentable_picardFunctor :
    (picardFunctor B hX hk fb).IsRepresentable :=
  PicRep.isRepresentable_picardFunctor' B hX hk fb

/-- (**EXTERNAL**, Stacks 0BA0 (1) over a non-closed field) given representability, `Pic⁰_{C/L}`
is proper, smooth and integral over `L`.  Intended proof: base change to `L^sep`
(`Pic⁰` commutes with base change since the curve has a rational point, `BaseChangePullback`);
the case `L = L^sep` is `universallyClosed_picardSchemeDegreeComponent_zero`,
`smoothOfRelativeDimension_picardSchemeDegreeComponent`; properness and smoothness descend along
the fpqc cover `Spec L^sep → Spec L`, and `Pic⁰` is geometrically integral since it is connected
with a rational point and smooth (so geometrically reduced), connectedness descending
(`Pic⁰_{L^sep}` irreducible hence `Pic⁰_L` irreducible, being the image). -/
theorem picardDegreeZero_proper_smooth_integral [(picardFunctor B hX hk fb).IsRepresentable] :
    IsProper (B.inclusion.map (picardSchemeDegreeComponent B hX hk fb σ hσ 0).hom) ∧
    Smooth (B.inclusion.map (picardSchemeDegreeComponent B hX hk fb σ hσ 0).hom) ∧
    IsIntegral (B.inclusion.obj (picardSchemeDegreeComponent B hX hk fb σ hσ 0).left) :=
  picardDegreeZero_proper_smooth_integral_aux B hX hk fb σ hσ


end KLOS.MordellWeil.Jacobian

end

/-! ### Assembly -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory Stacks.PicardFunctor
open scoped CategoryTheory.MonObj

universe v

namespace KLOS.MordellWeil.Jacobian

/-- A big fppf site carrying the curve and the base field, with the structure morphism. -/
theorem exists_bigFppfSite_data {L : Type v} [Field L] {C : Scheme.{v}} (f : C ⟶ Spec (.of L)) :
    ∃ (B : BigFppfSite.{v}) (hX : B.Contains C) (hk : B.Contains (Spec (.of L)))
      (fb : B.obj hX ⟶ B.obj hk), B.inclusion.map fb = f := by
  have : Small.{v} ({C, Spec (.of L)} : Set Scheme.{v}) := inferInstance
  obtain ⟨B, hB⟩ := BigFppfSite.exists_containing ({C, Spec (.of L)} : Set Scheme.{v})
  have hX : B.Contains C := hB _ (by simp)
  have hk : B.Contains (Spec (.of L)) := hB _ (by simp)
  exact ⟨B, hX, hk, B.inclusion.preimage (X := B.obj hX) (Y := B.obj hk) f,
    B.inclusion.map_preimage _⟩

/-- **The Jacobian of a pointed curve over an arbitrary field** (shared lemma for nodes `JAC` and
`J-model`): `Pic⁰(C) ≃+ J(L)` with `J` an abelian variety, `J(L) = Hom(𝟙, J)`. -/
theorem exists_abelianVariety_homPoints (L : Type v) [Field L] (C : Scheme.{v})
    (f : C ⟶ Spec (.of L))
    [IsCurve L f] [IsProper f] [Smooth f] [GeometricallyIrreducible f] [IsProjectiveVariety L f]
    (hdim : topologicalKrullDim C ≤ 1) (σ : Spec (.of L) ⟶ C) (hσ : σ ≫ f = 𝟙 _) :
    ∃ (J : Over (Spec (.of L))) (_ : GrpObj J) (_ : IsCommMonObj J) (_ : IsAbelianVariety L J),
      Nonempty (Additive (𝟙_ (Over (Spec (.of L))) ⟶ J) ≃+ picardDegreeZero L f hdim) := by
  obtain ⟨B, hX, hk, fb, rfl⟩ := exists_bigFppfSite_data f
  have := isRepresentable_picardFunctor B hX hk fb
  obtain ⟨h1, h2, h3⟩ := picardDegreeZero_proper_smooth_integral B hX hk fb σ hσ
  have hAV := isAbelianVariety_picardDegreeZero B hX hk fb σ hσ h1 h2 h3
  have hJ : IsAbelianVariety L (jacobianGrp B hX hk fb σ hσ).X :=
    { toIsProperVariety := inferInstanceAs (IsProperVariety L
        (picardDegreeZeroSubgroup B hX hk fb σ hσ).carrier.X.hom)
      toGeometricallyIntegral := inferInstanceAs (GeometricallyIntegral
        (picardDegreeZeroSubgroup B hX hk fb σ hσ).carrier.X.hom) }
  refine ⟨(jacobianGrp B hX hk fb σ hσ).X, inferInstance,
    isCommMonObj_of_isProper_of_geometricallyIntegral _, hJ, ⟨?_⟩⟩
  exact jacobianPointsAddEquiv B hX hk fb σ hσ hdim

end KLOS.MordellWeil.Jacobian

end
