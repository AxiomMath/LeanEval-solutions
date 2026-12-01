module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.E123Model
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.GSettingAffine
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GNodes
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GGlueFinal
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Jacobian
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.E123SpreadSection
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.E123SpreadModelCore

set_option maxSynthPendingDepth 3

/-!
# E0 wiring for `lang_neron_bar_weak` (Jacobian form): statement list (see plan)

* `exists_spread_curve` (G1): spread a pointed smooth projective curve `C/K'` to `T → Spec Ab`.
* chart compatibility (G2), generic fibre identification (G3), assembly (G4): in progress.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  CartesianMonoidalCategory KLOS.Neron KLOS.Neron.Spec KLOS.Descent KLOS.MordellWeil KLOS.MordellWeil.Weak

universe u

namespace KLOS.Descent.E123

/-- **G1 (spreading out a pointed curve).**  `Ab0` a finitely generated `Fb`-domain with
`Frac Ab0 = K'`, `C/K'` a pointed smooth projective geometrically irreducible curve.  After inverting
some `s ≠ 0`, `C` is the generic fibre of a smooth projective family of curves `π : T ⟶ Spec Ab`
with geometrically connected fibres and a section `σ'` restricting to the point `σ`. -/
theorem exists_spread_curve (Fb K' : Type u) [Field Fb] [Field K'] [Algebra Fb K']
    (Ab0 : Type u) [CommRing Ab0] [IsDomain Ab0] [Algebra Fb Ab0] [Algebra.FiniteType Fb Ab0]
    [Algebra Ab0 K'] [IsScalarTower Fb Ab0 K'] [IsFractionRing Ab0 K']
    (C : Scheme.{u}) (f : C ⟶ Spec (.of K')) [IsCurve K' f] [IsProper f] [Smooth f]
    [GeometricallyIrreducible f] [IsProjectiveVariety K' f]
    (σ : Spec (.of K') ⟶ C) (hσ : σ ≫ f = 𝟙 _) :
    ∃ (s : Ab0) (_ : s ≠ 0), ∀ (Ab : Type u) [CommRing Ab] [Algebra Ab0 Ab] [IsLocalization.Away s Ab]
      [Algebra Ab K'] [IsScalarTower Ab0 Ab K'],
      ∃ (T : Scheme.{u}) (π : T ⟶ Spec (CommRingCat.of Ab))
        (σ' : Spec (CommRingCat.of Ab) ⟶ T) (_ : σ' ≫ π = 𝟙 _)
        (e : pullback π (Spec.map (CommRingCat.ofHom (algebraMap Ab K'))) ≅ C),
        SmoothOfRelativeDimension 1 π ∧ IsProjectiveMorphism π ∧ GeomConnectedFibres π ∧
        e.hom ≫ f = pullback.snd _ _ ∧
        pullback.lift (Spec.map (CommRingCat.ofHom (algebraMap Ab K')) ≫ σ') (𝟙 _)
          (by simp [‹σ' ≫ π = 𝟙 _›]) ≫ e.hom = σ := by
  obtain ⟨s₀, hs₀, hm⟩ := exists_spread_model Fb K' Ab0 C f
  exact exists_spread_section K' Ab0 C f σ hσ s₀ hs₀ hm

end KLOS.Descent.E123

end
