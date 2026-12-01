module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.FamilyFibre
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.FamilyPoints
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.ReducedFibre.OpenLocus

set_option maxSynthPendingDepth 3

/-!
# The universal divisor over `𝔸ⁿ ∖ 0`, for abstract data
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace KLOS.Family

variable {X : Scheme.{u}} {κ : Type u} [Field κ] {g : X ⟶ Spec (.of κ)} {M : X.Modules}
  [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M]

/-- **The universal divisor** over `𝔸ⁿ ∖ 0`, for abstract data. -/
theorem exists_universalDivisor_generic [IsIntegral X] [IsProper g] [LocallyOfFiniteType g]
    (hr : GeometricallyReduced g) (hi : GeometricallyIrreducible g) {n : ℕ} {b : Fin n → Γ(M, ⊤)}
    (hb : IndepSections g M b) :
    ∃ (Z : Scheme.{u}) (π : Z ⟶ (punctured κ n : Scheme.{u})),
      IsProper π ∧ FinitePresentation π ∧ Flat π ∧
      ∀ (c : Fin n → κ) (hc : pointOfCoords c ∈ punctured κ n),
        GeometricallyReduced (π.fiberToSpecResidueField ⟨pointOfCoords c, hc⟩) ↔
          GeometricallyReduced ((zeroScheme X M (∑ i, algOf g (c i) • b i)).subschemeι ≫ g) := by
  set V := punctured κ n with hV
  set h := openH V with hh
  set a : Fin n → Γ((V : Scheme.{u}), ⊤) := fun i => coord V i with ha
  set Zu := zeroScheme (pullback g h) ((Scheme.Modules.pullback (pullback.fst g h)).obj M)
    (secOf M (pullback.fst g h) b (fun i => (pullback.snd g h).appTop (a i))) with hZu
  have hflat : Flat (Zu.subschemeι ≫ pullback.snd g h) := by
    refine flat_zeroScheme_univ hr hi hb h a ?_
    intro t
    have ht : ∃ i, (MvPolynomial.X i : MvPolynomial (Fin n) κ) ∉
        (show PrimeSpectrum (MvPolynomial (Fin n) κ) from t.1).asIdeal := by
      by_contra hcon
      push Not at hcon
      exact t.2 ((PrimeSpectrum.mem_zeroLocus _ _).2 (Set.range_subset_iff.2 hcon))
    obtain ⟨i, hi⟩ := ht
    exact ⟨i, fromSpecResidueField_appTop_coord_ne_zero V t i hi⟩
  refine ⟨Zu.subscheme, Zu.subschemeι ≫ pullback.snd g h, ?_, ⟨?_, ?_, ?_⟩, hflat, ?_⟩
  · infer_instance
  · infer_instance
  · infer_instance
  · infer_instance
  · intro c hc
    obtain ⟨j, e, hj, he, hjc⟩ := exists_rationalPoint V c hc
    exact geometricallyReduced_fiber_iff (g := g) b h a j hj c hjc _ e he

end KLOS.Family

end
