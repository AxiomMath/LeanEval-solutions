module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.NeronLines.Defs

set_option maxSynthPendingDepth 3

/-!
# Base change of the hypotheses and of fibres
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KLOS.Neron

universe u

namespace KLOS.Ji

/-- The hypotheses on the family of curves `π : T ⟶ U` in Néron's theorem (everything in
`Setting`/`SettingPn` except the base): smooth projective of relative dimension one with
geometrically connected fibres. -/
structure FamCurve {T U : Scheme.{u}} (π : T ⟶ U) : Prop where
  smooth : SmoothOfRelativeDimension 1 π
  projective : IsProjectiveMorphism π
  connected : GeomConnectedFibres π

variable {k : Type u} [Field k] {U T V T' : Scheme.{u}}

theorem SettingPn.fam {m : ℕ} {j : U ⟶ Pn k m} {π : T ⟶ U} (h : SettingPn k m U T j π) :
    FamCurve π := ⟨h.smooth, h.projective, h.connected⟩

/-- `FamCurve` is stable under base change. -/
theorem FamCurve.of_isPullback {π : T ⟶ U} {π' : T' ⟶ V} {τ : T' ⟶ T} {σ : V ⟶ U}
    (h : FamCurve π) (sq : IsPullback τ π' π σ) : FamCurve π' where
  smooth := by
    have := smoothOfRelativeDimension_isStableUnderBaseChange (n := 1)
    exact MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1) sq h.smooth
  projective := by
    have hp := h.projective.baseChange σ
    have : π' = sq.isoPullback.hom ≫ pullback.snd π σ := (sq.isoPullback_hom_snd).symm
    rw [this]
    obtain ⟨n, i, hi, hif⟩ := hp
    exact ⟨n, sq.isoPullback.hom ≫ i, inferInstance, by rw [Category.assoc, hif]⟩
  connected := by
    intro L _ y
    have h1 := IsPullback.of_hasPullback π' y
    have h2 := h1.paste_horiz sq
    have e := h2.isoPullback
    have := h.connected L (y ≫ σ)
    exact (Scheme.homeoOfIso e).symm.surjective.connectedSpace (Scheme.homeoOfIso e).symm.continuous

/-- The fibre of a base change over a point is the fibre of the original family. -/
theorem exists_fibre_iso {π : T ⟶ U} {π' : T' ⟶ V} {τ : T' ⟶ T} {σ : V ⟶ U}
    (sq : IsPullback τ π' π σ) (v : Spec (CommRingCat.of k) ⟶ V) :
    ∃ e : fibre π' v ≅ fibre π (v ≫ σ), e.hom ≫ fibreι π (v ≫ σ) = fibreι π' v ≫ τ := by
  have h2 := (IsPullback.of_hasPullback π' v).paste_horiz sq
  exact ⟨h2.isoPullback, h2.isoPullback_hom_fst⟩

end KLOS.Ji

end
