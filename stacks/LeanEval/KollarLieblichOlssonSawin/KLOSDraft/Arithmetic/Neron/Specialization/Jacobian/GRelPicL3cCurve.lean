module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.GDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Small.Curve

set_option maxSynthPendingDepth 3

/-!
# Fibres of `π` over field points are curves (leaf (d) of `RelPicL3cJac`)

Route:
1. `baseChange_hyps_general`: smoothness of relative dimension one, projectivity and geometric
   connectedness of the fibres are stable under base change `W ⟶ U` (for connectedness: paste the
   pullback squares and use `T ×_U (Y ×_W V) ≅ (T ×_U W) ×_W Y`-type isomorphisms).
2. `baseFibre_curve`: apply to `Spec.map ψ ≫ c.ι : Spec M ⟶ U` and then
   `KLOS.MordellWeil.Small.curve_instances'`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

open KLOS.Descent.Lnt (GSetting)

universe u

namespace KLOS.Neron.Spec.G.R2.Curve

theorem baseChange_hyps_general {T U W : Scheme.{u}} (π : T ⟶ U) (g : W ⟶ U)
    (h1 : SmoothOfRelativeDimension 1 π) (h2 : IsProjectiveMorphism π)
    (h3 : KLOS.Neron.GeomConnectedFibres π) :
    SmoothOfRelativeDimension 1 (pullback.snd π g) ∧
      IsProjectiveMorphism (pullback.snd π g) ∧
      KLOS.Neron.GeomConnectedFibres (pullback.snd π g) := by
  have := smoothOfRelativeDimension_isStableUnderBaseChange 1
  have P1 := IsPullback.of_hasPullback π g
  refine ⟨MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1) P1 h1,
    IsProjectiveMorphism.baseChange h2 _, ?_⟩
  intro L' _ y
  have P2 := IsPullback.of_hasPullback (pullback.snd π g) y
  have P3 : IsPullback (pullback.fst (pullback.snd π g) y ≫ pullback.fst π g)
      (pullback.snd (pullback.snd π g) y) π (y ≫ g) := P2.paste_horiz P1
  have h := h3 L' (y ≫ g)
  have e := P3.isoPullback
  exact (e.hom.homeomorph.symm.surjective).connectedSpace e.hom.homeomorph.symm.continuous

open Polynomial in
theorem baseFibre_curve_aux {k : Type u} [Field k] {U T : Scheme.{u}} {Cb : Scheme.{u}} {cb : Cb ⟶ Spec (CommRingCat.of k)} {j : U ⟶ Cb} {π : T ⟶ U}
    {Ab' : Type u} [CommRing Ab'] [Algebra k Ab'] [IsGBase k Ab'] (h : GSetting k Cb U T cb j π) (c' : Chart (j ≫ cb) Ab')
    {M : Type u} [Field M] (ψ : Ab' →+* M) :
    IsCurve M (baseFibreπ c' π ψ) ∧ Smooth (baseFibreπ c' π ψ) ∧ IsProper (baseFibreπ c' π ψ) := by
  obtain ⟨h1, h2, h3⟩ := baseChange_hyps_general π (Spec.map (CommRingCat.ofHom ψ) ≫ c'.ι)
    h.smooth h.projective h.connected
  obtain ⟨hc, hp, hs, -, -⟩ := KLOS.MordellWeil.Small.curve_instances' M _ _ h1 h2 h3
  exact ⟨hc, hs, hp⟩

end KLOS.Neron.Spec.G.R2.Curve

end
