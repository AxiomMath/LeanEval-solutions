module

public import StacksFrontier.AlgebraicGeometry.PicardScheme.CurvePicard.DegreeComponentProper
public import StacksFrontier.AlgebraicGeometry.Picard.HilbertFunctorRepresentableAmbientRankOne
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.SectionSchemeTheoreticImage

set_option maxSynthPendingDepth 3

/-!
# A rational point of degree one on the Picard functor
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.PicardFunctor Opposite

universe u

namespace KLOS.MordellWeil.Jacobian.PicDescent

variable {k : Type u} [Field k] (B : BigFppfSite.{u}) {X : Scheme.{u}} (hX : B.Contains X)
  (hk : B.Contains (Spec (.of k))) (f : B.obj hX ⟶ B.obj hk)
  [IsCurve k (B.inclusion.map f)] [GeometricallyIrreducible (B.inclusion.map f)]
  [Smooth (B.inclusion.map f)] [IsProper (B.inclusion.map f)]
  [IsProjectiveVariety k (B.inclusion.map f)]
  (σ : Spec (.of k) ⟶ X) (hσ : σ ≫ B.inclusion.map f = 𝟙 _)
  [(picardFunctor B hX hk f).IsRepresentable]

/-- The rational point `σ` as a degree-one Hilbert family over the base. -/
def sectionHilbertFamily :
    Stacks.Hilbert.HilbertFamily (Over.mk (B.inclusion.map f))
      (Over.mk (B.inclusion.map (baseObj B hk).hom)) 1 :=
  let s : Spec (.of k) ⟶ ((Over.pullback (B.inclusion.map (baseObj B hk).hom)).obj
      (Over.mk (B.inclusion.map f))).left :=
    pullback.lift σ (𝟙 _) (by simpa using hσ)
  have hs : s ≫ ((Over.pullback (B.inclusion.map (baseObj B hk).hom)).obj
      (Over.mk (B.inclusion.map f))).hom = 𝟙 _ := by
    exact pullback.lift_snd _ _ _
  haveI : IsClosedImmersion s := isClosedImmersion_of_comp_eq_id _ s hs
  { ideal := s.ker
    isFiniteLocallyFreeOfRank := by
      exact @Stacks.Morphisms.isFiniteLocallyFreeOfRank_one_of_isIso _ _ _
        (isIso_subschemeι_ker_comp_of_section _ s hs) }

include σ hσ in
/-- **There is a `k`-rational point of the Picard functor of degree one**: the class of `𝒪_X(σ)`. -/
theorem exists_mem_curveDegreeSubfunctor_one' :
    ∃ c : (picardFunctor B hX hk f).obj (op (baseObj B hk)),
      c ∈ (curveDegreeSubfunctor B hX hk f σ hσ 1).obj (op (baseObj B hk)) :=
  ⟨_, (Stacks.AbelMap.familyPoint B hX hk f
    (isDegreeComponent_curveDegreeSubfunctor B hX hk f σ hσ 1) (baseObj B hk)
    (sectionHilbertFamily B hX hk f σ hσ)).2⟩

end KLOS.MordellWeil.Jacobian.PicDescent

end
