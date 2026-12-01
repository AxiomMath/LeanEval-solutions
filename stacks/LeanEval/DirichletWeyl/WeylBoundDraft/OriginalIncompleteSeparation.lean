module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalIncompleteEisenstein
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.MeasureTheory.Covering.Besicovitch

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalIncompleteSeparation
open Complex MeasureTheory Set CompactQuotientL2 CuspNebentypus RationalCuspAtlas
open scoped ComplexConjugate ContDiff
variable {q : ℕ} [NeZero q]

/-- Annihilation of actual incomplete packets forces the actual normalized cusp mean to vanish. -/
theorem mean_zero_of_inner_zero (χ : DirichletCharacter ℂ q) (F : DomainL2 q)
    (σ : KloostermanCosets.SL2) (hs : Singular χ σ)
    (h : ∀ φ : PositiveTestSpace.space, inner ℂ F (OriginalIncompleteEisenstein.value χ σ φ) = 0) :
    HorizontalMeanPairing.mean (fun z => CuspidalZeroMode.representative χ F
      (CuspScaling.scaling q σ • z)) =ᵐ[volume.restrict (Ioi (0:ℝ))] 0 := by
  apply (ae_restrict_iff' measurableSet_Ioi).mpr
  apply IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero isOpen_Ioi
    (OriginalMeanLocal.locallyIntegrableOn χ F σ)
  intro φ hφ hc ht
  exact (OriginalIncompleteEisenstein.inner_eq_mean χ F σ hs ⟨φ, hφ, hc, ht⟩).symm.trans
    (h ⟨φ, hφ, hc, ht⟩)

/-- The annihilator of all actual singular-atlas incomplete packets is precisely the original cusp space. -/
theorem inner_zero_iff_mem (χ : DirichletCharacter ℂ q) (F : DomainL2 q) :
    (∀ i : Orbits q, Singular χ (matrix i) → ∀ φ : PositiveTestSpace.space,
      inner ℂ F (OriginalIncompleteEisenstein.value χ (matrix i) φ) = 0) ↔
        F ∈ CuspidalZeroModeClosed.closedSubmodule χ := by
  constructor
  · intro h
    rw [CuspidalZeroModeClosed.mem_closed_iff]
    intro i hi
    filter_upwards [mean_zero_of_inner_zero χ F (matrix i) hi (h i hi),
      CuspidalZeroModeClosed.slices_integrable_all χ F (matrix i)] with y hy hint
    refine ⟨hint, ?_⟩
    rw [OriginalMeanLocal.mean_eq] at hy
    simpa only [Pi.zero_apply, map_eq_zero] using hy
  · intro h i hi φ
    exact OriginalIncompleteEisenstein.inner_eq_zero χ F h i hi φ

end DirichletWeylBound.OriginalIncompleteSeparation
