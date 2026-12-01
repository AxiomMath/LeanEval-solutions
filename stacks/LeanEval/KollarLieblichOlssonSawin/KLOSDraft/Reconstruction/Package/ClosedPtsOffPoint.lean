module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.ReducedDivL3
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.ReducedDiv
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.ReducedDivChart

set_option maxSynthPendingDepth 3

/-!
# Reducedness of charts away from an open subscheme
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Order

universe u

namespace KLOS

/-- If the inverse image `J ∩ Y` of the closed subscheme of `J` under an open immersion `ι : Y ⟶ X`
is reduced, then the chart ring `Γ(X, U)/J(U)` is reduced for every affine open `U` inside the image
of `ι`. -/
theorem isReduced_chart_of_isReduced_comap {X Y : Scheme.{u}} (ι : Y ⟶ X) [IsOpenImmersion ι]
    (J : X.IdealSheafData) (hred : IsReduced (J.comap ι).subscheme) (U : X.affineOpens)
    (hU : (U : Set X) ⊆ Set.range ι) : _root_.IsReduced (Γ(X, U) ⧸ J.ideal U) := by
  haveI : IsReduced (pullback ι J.subschemeι) :=
    isReduced_of_isOpenImmersion (J.comapIso ι).inv
  haveI : IsOpenImmersion (J.subschemeCover.f U) := J.subschemeCover.openCover.map_prop U
  have hrange : Set.range (J.subschemeCover.f U ≫ J.subschemeι) ⊆ Set.range ι := by
    rintro _ ⟨t, rfl⟩
    apply hU
    have : (J.subschemeCover.f U).base t ∈ (J.subschemeCover.f U).opensRange := ⟨t, rfl⟩
    rw [J.opensRange_subschemeCover_map] at this
    exact this
  let l : Spec (J.subschemeCover.X U) ⟶ Y := IsOpenImmersion.lift ι (J.subschemeCover.f U ≫ J.subschemeι) hrange
  have hl : l ≫ ι = J.subschemeCover.f U ≫ J.subschemeι := IsOpenImmersion.lift_fac _ _ _
  let w : Spec (J.subschemeCover.X U) ⟶ pullback ι J.subschemeι :=
    pullback.lift l (J.subschemeCover.f U) hl
  have hw : w ≫ pullback.snd ι J.subschemeι = J.subschemeCover.f U := pullback.lift_snd _ _ _
  haveI : IsOpenImmersion w := by
    have : IsOpenImmersion (w ≫ pullback.snd ι J.subschemeι) := by rw [hw]; infer_instance
    exact IsOpenImmersion.of_comp w (pullback.snd ι J.subschemeι)
  haveI : IsReduced (Spec (J.subschemeCover.X U)) := isReduced_of_isOpenImmersion w
  exact (affine_isReduced_iff (J.subschemeCover.X U)).1 this

section Model

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {Y : Scheme.{u}}
  {κ : Type u} [Field κ] [Algebra κ X.functionField] {S : KStr X κ} {E : Div X}

/-- The `S₁` step at a closed point, through the chart criterion: if the zero scheme of a nonzero
section `f` of the model of `𝒪(E)` is reduced after inverse image under an open immersion `ι` whose
image contains all codimension-one points (e.g. the complement of a closed point, as `dim ≥ 2`), then the zero
scheme of `f` is geometrically reduced. (By L4, `Γ(U)/(a)` is reduced iff `a` is squarefree at the
codimension-one points of `U`, and reducedness at those points is detected off `ι`.) -/
theorem SheafModel.geometricallyReduced_zeroToSpec_of_comap [CharZero κ] [IsNormal X]
    (hc : IsConstantField X κ) (hE : IsBasisAmple X E) (Mo : SheafModel S E) {f : L κ E}
    (hf : f ≠ 0) (ι : Y ⟶ X) [IsOpenImmersion ι]
    (hι : ∀ x : X, x ∉ Set.range ι → coheight x ≠ 1)
    (hred : IsReduced ((zeroScheme X Mo.M (Mo.e f)).comap ι).subscheme) :
    GeometricallyReduced (Mo.zeroToSpec f) := by
  haveI : PerfectField κ := PerfectField.ofCharZero
  refine (geometricallyReduced_iff_isReduced _).2 ?_
  refine (isReduced_subscheme_iff_of_cover (zeroScheme X Mo.M (Mo.e f))
    {U | ∃ g, E.IsChart U.1 g ∧ Nonempty U.1} (fun x => ?_)).2 ?_
  · obtain ⟨U, hU, hx, g, hg⟩ := exists_chart_of_isBasisAmple hE x
    exact ⟨⟨U, hU⟩, ⟨g, hg, ⟨⟨x, hx⟩⟩⟩, hx⟩
  · rintro V ⟨g, hg, hne⟩
    haveI := hne
    obtain ⟨a, ha⟩ := hg.exists_section hc f
    rw [Mo.zeroScheme_ideal_eq hc V.2 hg f a ha]
    have hfg : (f : X.functionField) / g ≠ 0 := by
      refine div_ne_zero (fun h => hf (Subtype.ext h)) hg.1
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact hfg (by rw [← ha]; simp)
    refine (reduced_quotient_iff V.2 ha0).2 fun Zp hZp => ?_
    have hZpι : Zp.1 ∈ Set.range ι := by
      by_contra h
      exact hι _ h Zp.2
    obtain ⟨W, hW, hZW, hWsub⟩ := exists_isAffineOpen_mem_and_subset
      (U := (⟨(V.1 : Set X) ∩ Set.range ι, V.1.2.inter (IsOpenImmersion.isOpen_range ι)⟩ : X.Opens))
      (x := Zp.1) ⟨hZp, hZpι⟩
    have hg' : E.IsChart W g := ⟨hg.1, fun Z hZ => hg.2 Z (hWsub hZ).1⟩
    haveI : Nonempty W := ⟨⟨Zp.1, hZW⟩⟩
    obtain ⟨a', ha'⟩ := hg'.exists_section hc f
    have ha0' : a' ≠ 0 := by
      rintro rfl
      exact hfg (by rw [← ha']; simp)
    have hred' := isReduced_chart_of_isReduced_comap ι (zeroScheme X Mo.M (Mo.e f)) hred ⟨W, hW⟩
      (fun x hx => (hWsub hx).2)
    rw [Mo.zeroScheme_ideal_eq hc hW hg' f a' ha'] at hred'
    have := (reduced_quotient_iff hW ha0').1 hred' Zp hZW
    rwa [ha', ← ha] at this

end Model

end KLOS

end
