module

public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.GenericResidueField
public import StacksFrontier.RingTheory.GeometricallyIntegral.FibreLocusSchemeBridge

set_option maxSynthPendingDepth 3

/-!
# Ring form of Stacks 0559 (`AlgebraicGeometry.geometricallyIrreducibleAfterShrinking`)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace KLOS.Irred

theorem exists_basicOpen_subset_locus_aux (D T : Type u) [CommRing D] [IsDomain D]
    [CommRing T] [Algebra D T] [Algebra.FiniteType D T]
    (h : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum D) ∈ Algebra.geometricallyIrreducibleFibreLocus D T) :
    ∃ a : D, a ≠ 0 ∧ (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum D)) ⊆
      Algebra.geometricallyIrreducibleFibreLocus D T := by
  rw [Algebra.exists_ne_zero_basicOpen_subset_geometricallyIrreducibleFibreLocus_iff_isOpen]
  rw [Algebra.mem_geometricallyIrreducibleFibreLocus_iff_fiberToSpecResidueField] at h
  let f : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of D) :=
    Spec.map (CommRingCat.ofHom (algebraMap D T))
  have hlft : LocallyOfFiniteType f := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact (RingHom.finiteType_algebraMap).mpr inferInstance
  have hqc : QuasiCompact f := inferInstance
  have hirr : IrreducibleSpace (Spec (CommRingCat.of D)) := inferInstance
  have hgen' : IsGenericPoint (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum D) Set.univ := by
    rw [isGenericPoint_def, PrimeSpectrum.closure_singleton]
    ext x
    simp [PrimeSpectrum.le_iff_specializes]
  have hgen : IsGenericPoint (α := Spec (CommRingCat.of D)) (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum D) Set.univ := hgen'
  obtain ⟨V, hV, hGI⟩ := geometricallyIrreducibleAfterShrinking f hirr hlft hqc _ hgen h
  rw [geometricallyIrreducible_morphismRestrict_iff_forall] at hGI
  obtain ⟨v0⟩ := hV
  refine ⟨((V : Set (Spec (CommRingCat.of D))) : Set (PrimeSpectrum D)), V.isOpen, ⟨v0.1, v0.2⟩, fun p hp => ?_⟩
  exact hGI ⟨p, hp⟩

end KLOS.Irred

end
