module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.Pless.BaseChange
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Jacobian.PicardDescent.Plumbing

set_option maxSynthPendingDepth 3

/-!
# Base change of a site-level curve to a field `L` in the site (Pless)

Given `fb : X → Spec K` in the site and a field `L/K` in the site, the base change `X_L → Spec L` is
again in the site (`fbF`), with the pullback square `hpF`; and it is a smooth projective
geometrically irreducible curve.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.PicardFunctor Opposite

universe u

namespace KLOS.Neron.Spec.Pless

variable {K : Type u} [Field K] (B : BigFppfSite.{u}) {X : Scheme.{u}} (hX : B.Contains X)
  (hk : B.Contains (Spec (CommRingCat.of K))) (fb : B.obj hX ⟶ B.obj hk)
  [IsCurve K (B.inclusion.map fb)] [GeometricallyIrreducible (B.inclusion.map fb)]
  [Smooth (B.inclusion.map fb)] [IsProper (B.inclusion.map fb)]
  [IsProjectiveVariety K (B.inclusion.map fb)]
  {L : Type u} [Field L] [Algebra K L] (hL : B.Contains (Spec (CommRingCat.of L)))

/-- `Spec L ⟶ Spec K` in the site. -/
def gF : B.obj hL ⟶ B.obj hk :=
  B.inclusion.preimage (X := B.obj hL) (Y := B.obj hk)
    (Spec.map (CommRingCat.ofHom (algebraMap K L)))

theorem inclusion_gF :
    B.inclusion.map (gF B hk hL) = Spec.map (CommRingCat.ofHom (algebraMap K L)) :=
  B.inclusion.map_preimage _

include hL in
/-- The base change `X_L` lies in the site. -/
theorem contains_baseChangeF :
    B.Contains (pullback (B.inclusion.map fb) (Spec.map (CommRingCat.ofHom (algebraMap K L)))) :=
  lt_of_le_of_lt (Scheme.size_le_of_locallyOfFiniteType_of_quasiCompact
    (pullback.snd (B.inclusion.map fb) (Spec.map (CommRingCat.ofHom (algebraMap K L))))) hL

/-- The structure morphism `X_L ⟶ Spec L` in the site. -/
def fbF : B.obj (contains_baseChangeF B hX hk fb hL) ⟶ B.obj hL :=
  B.inclusion.preimage (X := B.obj (contains_baseChangeF B hX hk fb hL)) (Y := B.obj hL)
    (pullback.snd (B.inclusion.map fb) (Spec.map (CommRingCat.ofHom (algebraMap K L))))

theorem inclusion_fbF :
    B.inclusion.map (fbF B hX hk fb hL) =
      pullback.snd (B.inclusion.map fb) (Spec.map (CommRingCat.ofHom (algebraMap K L))) :=
  B.inclusion.map_preimage _

/-- The projection `X_L ⟶ X` in the site. -/
def pF : B.obj (contains_baseChangeF B hX hk fb hL) ⟶ B.obj hX :=
  B.inclusion.preimage (X := B.obj (contains_baseChangeF B hX hk fb hL)) (Y := B.obj hX)
    (pullback.fst (B.inclusion.map fb) (Spec.map (CommRingCat.ofHom (algebraMap K L))))

theorem inclusion_pF :
    B.inclusion.map (pF B hX hk fb hL) =
      pullback.fst (B.inclusion.map fb) (Spec.map (CommRingCat.ofHom (algebraMap K L))) :=
  B.inclusion.map_preimage _

theorem hpF : IsPullback (B.inclusion.map (pF B hX hk fb hL))
    (B.inclusion.map (fbF B hX hk fb hL)) (B.inclusion.map fb) (B.inclusion.map (gF B hk hL)) := by
  rw [inclusion_pF, inclusion_fbF, inclusion_gF]
  exact IsPullback.of_hasPullback _ _

section Instances

theorem hpF' : IsPullback (B.inclusion.map (pF B hX hk fb hL))
    (B.inclusion.map (fbF B hX hk fb hL)) (B.inclusion.map fb)
    (Spec.map (CommRingCat.ofHom (algebraMap K L))) := by
  have := hpF B hX hk fb hL
  rwa [inclusion_gF] at this

instance isCurve_fbF : IsCurve L (B.inclusion.map (fbF B hX hk fb hL)) :=
  KLOS.MordellWeil.Jacobian.PicDescent.isCurve_of_isPullback_baseChange (hpF' B hX hk fb hL)

instance geometricallyIrreducible_fbF :
    GeometricallyIrreducible (B.inclusion.map (fbF B hX hk fb hL)) :=
  KLOS.MordellWeil.Jacobian.PicDescent.geometricallyIrreducible_of_isPullback_baseChange
    (hpF' B hX hk fb hL)

instance smooth_fbF : Smooth (B.inclusion.map (fbF B hX hk fb hL)) :=
  KLOS.MordellWeil.Jacobian.PicDescent.smooth_of_isPullback_baseChange (hpF' B hX hk fb hL)

instance isProper_fbF : IsProper (B.inclusion.map (fbF B hX hk fb hL)) :=
  KLOS.MordellWeil.Jacobian.PicDescent.isProper_of_isPullback_baseChange (hpF' B hX hk fb hL)

instance isProjectiveVariety_fbF : IsProjectiveVariety L (B.inclusion.map (fbF B hX hk fb hL)) :=
  KLOS.MordellWeil.Jacobian.PicDescent.isProjectiveVariety_of_isPullback_baseChange
    (hpF' B hX hk fb hL)

end Instances

end KLOS.Neron.Spec.Pless

end
