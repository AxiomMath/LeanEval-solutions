module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Spreading.Defs
public import StacksFrontier.AlgebraicGeometry.Morphisms.EtaleNeighbourhood.AffineApproximationFibre
public import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.IrreducibleComponents

set_option maxSynthPendingDepth 3

/-!
# Spreading out geometric irreducibility (E2d, irreducible half)

EGA IV₃ 9.7.7: the locus of the base over which the fibre is geometrically irreducible is locally
constructible; if it contains the generic point of a Noetherian integral base, it contains a
nonempty basic open `D(a)`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology

universe u

namespace KLOS.MordellWeil.Weak.Spreading

/-- A constructible subset of a space containing a point `η` of dense closure contains an open
neighbourhood of `η`. -/
theorem IsConstructible.exists_isOpen_mem_subset {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsConstructible s) (η : X) (hη : Dense ({η} : Set X)) (h : η ∈ s) :
    ∃ U : Set X, IsOpen U ∧ η ∈ U ∧ U ⊆ s := by
  have key : (η ∈ s → ∃ U : Set X, IsOpen U ∧ η ∈ U ∧ U ⊆ s) ∧
      (η ∉ s → ∃ U : Set X, IsOpen U ∧ η ∈ U ∧ U ⊆ sᶜ) := by
    clear h
    induction hs using IsConstructible.empty_union_induction with
    | open_retrocompact U hU hc =>
      refine ⟨fun h => ⟨U, hU, h, le_rfl⟩, fun h => ?_⟩
      have : U = ∅ := by
        by_contra hne
        obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.2 hne
        obtain ⟨y, hy, hy'⟩ := hη.inter_open_nonempty U hU ⟨x, hx⟩
        rw [Set.mem_singleton_iff.1 hy'] at hy
        exact h hy
      exact ⟨Set.univ, isOpen_univ, trivial, by simp [this]⟩
    | union s hs t ht ihs iht =>
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rcases h with h | h
        · obtain ⟨U, a, b, c⟩ := ihs.1 h
          exact ⟨U, a, b, c.trans Set.subset_union_left⟩
        · obtain ⟨U, a, b, c⟩ := iht.1 h
          exact ⟨U, a, b, c.trans Set.subset_union_right⟩
      · obtain ⟨U, a, b, c⟩ := ihs.2 (fun h' => h (Or.inl h'))
        obtain ⟨V, a', b', c'⟩ := iht.2 (fun h' => h (Or.inr h'))
        refine ⟨U ∩ V, a.inter a', ⟨b, b'⟩, ?_⟩
        intro x hx hx'
        rcases hx' with hx' | hx'
        · exact c hx.1 hx'
        · exact c' hx.2 hx'
    | compl s hs ih =>
      refine ⟨fun h => ?_, fun h => ?_⟩
      · exact ih.2 (by simpa using h)
      · obtain ⟨U, a, b, c⟩ := ih.1 (by simpa using h)
        exact ⟨U, a, b, by simpa using c⟩
  exact key.1 h

/-- **(EGA IV₃ 9.7.7, irreducible half.)** Geometric irreducibility of the generic fibre spreads
to a nonempty open of the base. -/
theorem exists_geometricallyIrreducible_of_generic (R₁ : Type u) [CommRing R₁] [IsDomain R₁]
    [IsNoetherianRing R₁] (K' : Type u) [Field K'] [Algebra R₁ K'] [IsFractionRing R₁ K']
    {X : Scheme.{u}} (f : X ⟶ Spec (.of R₁)) [LocallyOfFinitePresentation f] [QuasiCompact f]
    [QuasiSeparated f]
    (hgen : GeometricallyIrreducible (pullback.snd f (specAlg R₁ K'))) :
    ∃ a : R₁, a ≠ 0 ∧ ∀ (T : Type u) [CommRing T] [Algebra R₁ T],
      IsUnit (algebraMap R₁ T a) → GeometricallyIrreducible (pullback.snd f (specAlg R₁ T)) := by
  set L : Set (Spec (.of R₁)) :=
    {y | GeometricallyIrreducible (f.fiberToSpecResidueField y)} with hL
  have hfp : FinitePresentation f := ⟨inferInstance, inferInstance, inferInstance⟩
  have hLc : IsLocallyConstructible L :=
    isLocallyConstructible_geometricallyIrreducible_fiber f hfp
  have hLc' : IsConstructible L :=
    hLc.isConstructible_of_subset_of_isCompact (Set.subset_univ _) isCompact_univ
  -- the generic point
  let η : Spec (.of R₁) := (⊥ : PrimeSpectrum R₁)
  have hdense : Dense ({η} : Set (Spec (.of R₁))) := by
    rw [dense_iff_closure_eq]
    show closure {(⊥ : PrimeSpectrum R₁)} = Set.univ
    rw [PrimeSpectrum.closure_singleton]
    ext p; simp [PrimeSpectrum.mem_zeroLocus]
  have hηL : η ∈ L := by
    have h1 := (GeometricallyIrreducible.iff_geometricallyIrreducible_fiber _).mp hgen
    have h2 := geometricallyIrreducibleFiberLocus_baseChange f (specAlg R₁ K')
    let y₀ : Spec (.of K') := (⊥ : PrimeSpectrum K')
    have h3 : (specAlg R₁ K') y₀ = η := by
      show PrimeSpectrum.comap (algebraMap R₁ K') ⊥ = ⊥
      ext x
      simp [PrimeSpectrum.comap, Ideal.comap_bot_of_injective _ (IsFractionRing.injective R₁ K')]
    have h4 : y₀ ∈ {y' | GeometricallyIrreducible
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
  · rw [GeometricallyIrreducible.iff_geometricallyIrreducible_fiber]
    intro y'
    have h2 := geometricallyIrreducibleFiberLocus_baseChange f (specAlg R₁ T)
    have : y' ∈ {y' | GeometricallyIrreducible ((pullback.snd f (specAlg R₁ T)).fiberToSpecResidueField y')} := by
      rw [h2]
      apply hUL
      apply haU
      intro hmem
      exact y'.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem hT)
    exact this

end KLOS.MordellWeil.Weak.Spreading

end
