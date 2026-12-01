module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.GSetting
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicR2_L5

set_option maxSynthPendingDepth 3

/-!
# L5 over an arbitrary regular integral Noetherian base `S → U`

`pic_trivial_on_fibres_of_baseChange`: for `h : Setting`, a regular integral Noetherian compact
scheme `S` with `g : S ⟶ U`, a line bundle `N` on `T_S = T ×_U S` that is trivial at the generic
point of `S` is trivial on every fibre `T_t`, `t : Spec L ⟶ S`.  This is the form used by the
leaves `poincare_hom`, `cls_eq_of_generic_pair`, `cls_eq_of_generic`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.SheafOfModules Scheme

open KLOS.Descent.Lnt (GSetting)

open KLOS.Neron.Spec.R2 (RegularFibration IsGenericFieldPoint)

universe u

namespace KLOS.Neron.Spec.G.R2

variable {k : Type u} [Field k] {U T : Scheme.{u}} {Cb : Scheme.{u}} {cb : Cb ⟶ Spec (CommRingCat.of k)} {j : U ⟶ Cb} {π : T ⟶ U}

/-- The base change `T ×_U S → S` of the Néron fibration over a regular integral Noetherian
compact scheme is a `RegularFibration`. -/
theorem regularFibration_of_baseChange (h : GSetting k Cb U T cb j π) {S : Scheme.{u}} (g : S ⟶ U)
    [hS : AlgebraicGeometry.IsIntegral S] [hN : IsLocallyNoetherian S] [hC : CompactSpace S]
    (hreg : AlgebraicGeometry.IsRegular S) : RegularFibration (pullback.snd π g) := by
  haveI := h.smooth
  haveI : Smooth π := SmoothOfRelativeDimension.smooth 1 π
  haveI : SmoothOfRelativeDimension 1 (pullback.snd π g) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange (n := 1)).of_isPullback
      (IsPullback.of_hasPullback π g) h.smooth
  haveI : IsProper π := isProper_of_isProjectiveMorphism π h.projective
  haveI : GeometricallyConnected (pullback.snd π g) := by
    refine ⟨fun K _ y Z fst snd hpb => ?_⟩
    have hpb' : IsPullback (fst ≫ pullback.fst π g) snd π (y ≫ g) :=
      IsPullback.paste_horiz hpb (IsPullback.of_hasPullback π g)
    haveI := h.connected K (y ≫ g)
    exact (Scheme.homeoOfIso hpb'.isoPullback).symm.surjective.connectedSpace
      (Scheme.homeoOfIso hpb'.isoPullback).symm.continuous
  exact ⟨hS, hN, hC, hreg, inferInstance, inferInstance, inferInstance,
    fun s => isIntegral_fiber_of_smooth_of_geometricallyConnected _ s⟩

/-- **Generic ⟹ everywhere over a regular integral base `S → U`.** -/
theorem pic_trivial_on_fibres_of_baseChange (h : GSetting k Cb U T cb j π) {S : Scheme.{u}} (g : S ⟶ U)
    [hS : AlgebraicGeometry.IsIntegral S] [IsLocallyNoetherian S] [CompactSpace S]
    (hreg : AlgebraicGeometry.IsRegular S) (N : (pullback π g).picardGroup)
    {K : Type u} [Field K] (η : Spec (CommRingCat.of K) ⟶ S) (hη : IsGenericFieldPoint η)
    (hN : pullbackPicardHom (pullback.fst (pullback.snd π g) η) N = 0)
    {L : Type u} [Field L] (t : Spec (CommRingCat.of L) ⟶ S) :
    pullbackPicardHom (pullback.fst (pullback.snd π g) t) N = 0 :=
  pic_trivial_on_fibres_general (regularFibration_of_baseChange h g hreg) η hη N hN t

end KLOS.Neron.Spec.G.R2

end
