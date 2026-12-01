module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Spreading.E2d.Irreducible
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.ReducedFibre.OpenLocus

set_option maxSynthPendingDepth 3

/-!
# Spreading out geometric reducedness (E2d, reduced half)

EGA IV₃ 9.7.7 (iii) / Stacks 0579: the locus of the base over which the fibre is geometrically
reduced is locally constructible; if it contains the generic point of a Noetherian integral base,
it contains a nonempty basic open `D(a)`.  Same proof as the irreducible half.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology

universe u

namespace KLOS.MordellWeil.Weak.Spreading

/-- **(EGA IV₃ 9.7.7, reduced half.)** Geometric reducedness of the generic fibre spreads to a
nonempty open of the base. -/
theorem exists_geometricallyReduced_of_generic (R₁ : Type u) [CommRing R₁] [IsDomain R₁]
    [IsNoetherianRing R₁] (K' : Type u) [Field K'] [Algebra R₁ K'] [IsFractionRing R₁ K']
    {X : Scheme.{u}} (f : X ⟶ Spec (.of R₁)) [LocallyOfFinitePresentation f] [QuasiCompact f]
    [QuasiSeparated f]
    (hgen : GeometricallyReduced (pullback.snd f (specAlg R₁ K'))) :
    ∃ a : R₁, a ≠ 0 ∧ ∀ (T : Type u) [CommRing T] [Algebra R₁ T],
      IsUnit (algebraMap R₁ T a) → GeometricallyReduced (pullback.snd f (specAlg R₁ T)) := by
  set L : Set (Spec (.of R₁)) :=
    {y | GeometricallyReduced (f.fiberToSpecResidueField y)} with hL
  have hLc : IsLocallyConstructible L := isLocallyConstructible_geometricallyReduced_fiber f
  have hLc' : IsConstructible L :=
    hLc.isConstructible_of_subset_of_isCompact (Set.subset_univ _) isCompact_univ
  let η : Spec (.of R₁) := (⊥ : PrimeSpectrum R₁)
  have hdense : Dense ({η} : Set (Spec (.of R₁))) := by
    rw [dense_iff_closure_eq]
    show closure {(⊥ : PrimeSpectrum R₁)} = Set.univ
    rw [PrimeSpectrum.closure_singleton]
    ext p; simp [PrimeSpectrum.mem_zeroLocus]
  have hηL : η ∈ L := by
    have h1 := (GeometricallyReduced.iff_geometricallyReduced_fiber _).mp hgen
    have h2 := geometricallyReduced_fiber_set_eq_preimage_of_isPullback f
      (pullback.snd f (specAlg R₁ K')) (pullback.fst f (specAlg R₁ K')) (specAlg R₁ K')
      (IsPullback.of_hasPullback f (specAlg R₁ K'))
    let y₀ : Spec (.of K') := (⊥ : PrimeSpectrum K')
    have h3 : (specAlg R₁ K') y₀ = η := by
      show PrimeSpectrum.comap (algebraMap R₁ K') ⊥ = ⊥
      ext x
      simp [PrimeSpectrum.comap, Ideal.comap_bot_of_injective _ (IsFractionRing.injective R₁ K')]
    have h4 : y₀ ∈ {y' | GeometricallyReduced
        ((pullback.snd f (specAlg R₁ K')).fiberToSpecResidueField y')} := h1 y₀
    rw [h2] at h4
    have h5 : (specAlg R₁ K') y₀ ∈ L := h4
    rwa [h3] at h5
  obtain ⟨U, hU, hηU, hUL⟩ := IsConstructible.exists_isOpen_mem_subset hLc' η hdense hηL
  obtain ⟨_, ⟨a, rfl⟩, hηa, haU⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hηU hU
  refine ⟨a, ?_, fun T _ _ hT => ?_⟩
  · rintro rfl
    exact hηa (by simp [η])
  · rw [GeometricallyReduced.iff_geometricallyReduced_fiber]
    intro y'
    have h2 := geometricallyReduced_fiber_set_eq_preimage_of_isPullback f
      (pullback.snd f (specAlg R₁ T)) (pullback.fst f (specAlg R₁ T)) (specAlg R₁ T)
      (IsPullback.of_hasPullback f (specAlg R₁ T))
    have : y' ∈ {y' | GeometricallyReduced
        ((pullback.snd f (specAlg R₁ T)).fiberToSpecResidueField y')} := by
      rw [h2]
      apply hUL
      apply haU
      intro hmem
      exact y'.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem hT)
    exact this

end KLOS.MordellWeil.Weak.Spreading

end
