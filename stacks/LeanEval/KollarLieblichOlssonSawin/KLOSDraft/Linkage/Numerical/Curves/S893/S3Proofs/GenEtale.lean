module

public import Mathlib

set_option maxSynthPendingDepth 3

/-!
# S3: generic étaleness of a finite domain extension in characteristic zero
-/

@[expose] public noncomputable section

universe u

namespace KLOS.S893.S3

open Algebra

section
variable {R S : Type u} [CommRing R] [CommRing S] [IsDomain R] [IsDomain S] [Algebra R S]
  [Module.IsTorsionFree R S] [CharZero R] [Algebra.IsIntegral R S]

/-- In characteristic zero the generic point of an integral domain extension is étale. -/
theorem isEtaleAt_bot : IsEtaleAt R (⊥ : Ideal S) := by
  have : IsFractionRing S (Localization.AtPrime (⊥ : Ideal S)) := by
    simpa [Ideal.primeCompl_bot] using Localization.isLocalization (M := (⊥ : Ideal S).primeCompl)
  let : Field (Localization.AtPrime (⊥ : Ideal S)) := IsFractionRing.toField S
  have : FaithfulSMul R (Localization.AtPrime (⊥ : Ideal S)) := by
    rw [faithfulSMul_iff_algebraMap_injective,
      IsScalarTower.algebraMap_eq R S (Localization.AtPrime ⊥)]
    exact (IsFractionRing.injective S _).comp (FaithfulSMul.algebraMap_injective R S)
  let := FractionRing.liftAlgebra R (Localization.AtPrime (⊥ : Ideal S))
  have : Algebra.IsAlgebraic (FractionRing R) (Localization.AtPrime ⊥) :=
    isAlgebraic_of_isFractionRing R S (FractionRing R) (Localization.AtPrime (⊥ : Ideal S))
  have : FormallyEtale (FractionRing R) (Localization.AtPrime (⊥ : Ideal S)) :=
    FormallyEtale.of_isSeparable _ _
  exact FormallyEtale.comp R (FractionRing R) (Localization.AtPrime ⊥)


/-- Generic étaleness: some `S_g` is formally étale over `R`, with `g ≠ 0` in `R`. -/
theorem exists_away_formallyEtale [FinitePresentation R S] :
    ∃ g : R, g ≠ 0 ∧ FormallyEtale R (Localization.Away (algebraMap R S g)) := by
  haveI := isEtaleAt_bot (R := R) (S := S)
  obtain ⟨f, hf, het⟩ := exists_etale_of_isEtaleAt (R := R) (A := S) (⊥ : Ideal S)
  have hf0 : f ≠ 0 := hf
  have hsub := (basicOpen_subset_etaleLocus_iff_etale (R := R) (A := S)).2 het
  have hne : (Ideal.span {f}).comap (algebraMap R S) ≠ ⊥ :=
    Ideal.comap_ne_bot_of_integral_mem hf0 (Ideal.mem_span_singleton_self f)
      (Algebra.IsIntegral.isIntegral f)
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨c, hc0, basicOpen_subset_etaleLocus_iff.1 ?_⟩
  intro P hP
  apply hsub
  show f ∉ P.asIdeal
  intro hfP
  apply hP
  have : algebraMap R S c ∈ Ideal.span {f} := hc
  exact (Ideal.span_le.2 (by simpa using hfP)) this

end

end KLOS.S893.S3

end
