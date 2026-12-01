module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspidalCompactEmbedding
public import LeanEval.DirichletWeyl.WeylBoundDraft.AutomorphicLaplacianResolvent

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalCuspidalResolvent
open CompactQuotientL2 EffectiveNebentypus AutomorphicVariationalResolvent
open scoped Topology
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- This is the precise outstanding invariance premise for the ORIGINAL full resolvent. -/
def Invariant : Prop := ∀ f ∈ CuspidalZeroModeClosed.closedSubmodule χ,
  resolvent (character χ) (norm_character χ) 1 zero_lt_one f ∈
    CuspidalZeroModeClosed.closedSubmodule χ

variable (hInv : Invariant χ)

/-- Literal restriction of the original R₁; no new form operator is introduced. -/
def restriction : CuspidalZeroModeClosed.closedSubmodule χ →L[ℂ]
    CuspidalZeroModeClosed.closedSubmodule χ :=
  (resolvent (character χ) (norm_character χ) 1 zero_lt_one).restrict
    (fun f hf => hInv f hf)

@[simp] theorem restriction_val (f : CuspidalZeroModeClosed.closedSubmodule χ) :
    (restriction χ hInv f).val =
      resolvent (character χ) (norm_character χ) 1 zero_lt_one f.val := rfl

/-- The original variational solution has values in the unchanged pullback form domain. -/
def formSolution : CuspidalZeroModeClosed.closedSubmodule χ →L[ℂ]
    CuspidalFormDomain.FormDomain χ :=
  ((solution (character χ) (norm_character χ) 1 zero_lt_one).comp
    (CuspidalZeroModeClosed.closedSubmodule χ).toSubmodule.subtypeL).codRestrict
      (CuspidalFormDomain.closedGraph χ).toSubmodule (fun f => hInv f.val f.property)

/-- The bounded factor is exactly the form lift of the ORIGINAL resolvent-domain vector. -/
theorem formSolution_eq_original_lift (f : CuspidalZeroModeClosed.closedSubmodule χ) :
    CuspidalFormDomain.toOriginal χ (formSolution χ hInv f) =
      AutomorphicLaplacian.formLift (character χ) (norm_character χ)
        (AutomorphicLaplacianResolvent.resolventLift (character χ) (norm_character χ)
          1 zero_lt_one f.val) := by
  have h := AutomorphicLaplacianResolvent.solution_of_operator (character χ)
    (norm_character χ) 1 zero_lt_one
      (AutomorphicLaplacianResolvent.resolventLift (character χ) (norm_character χ)
        1 zero_lt_one f.val)
  rw [AutomorphicLaplacianResolvent.resolvent_right_inverse] at h
  exact h

@[simp] theorem factorization :
    (CuspidalFormDomain.cuspidalInclusion χ).comp (formSolution χ hInv) = restriction χ hInv := rfl

/-- Genuine compactness follows from the proved original cuspidal form embedding. -/
theorem compact : IsCompactOperator (restriction χ hInv) := by
  rw [← factorization]
  exact (CuspidalCompactEmbedding.compact_cuspidalInclusion χ).comp_clm (formSolution χ hInv)

theorem injective : Function.Injective (restriction χ hInv) := by
  intro f g h
  apply Subtype.ext
  exact resolvent_injective (character χ) (norm_character χ) 1 zero_lt_one
    (congrArg Subtype.val h)

theorem symmetric : (restriction χ hInv).IsSymmetric := by
  intro f g
  exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (resolvent_selfAdjoint (character χ) (norm_character χ) 1 zero_lt_one) f.val g.val

theorem selfAdjoint : IsSelfAdjoint (restriction χ hInv) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (symmetric χ hInv)

theorem positive : (restriction χ hInv).IsPositive := by
  refine ⟨symmetric χ hInv, ?_⟩
  intro f
  exact (resolvent_positive (character χ) (norm_character χ) 1 zero_lt_one).2 f.val

theorem norm_le_one : ‖restriction χ hInv‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  change ‖resolvent (character χ) (norm_character χ) 1 zero_lt_one f.val‖ ≤ _
  calc
    _ ≤ ‖resolvent (character χ) (norm_character χ) 1 zero_lt_one‖ * ‖f.val‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right
      (by simpa using norm_resolvent_le (character χ) (norm_character χ) 1 zero_lt_one)
      (norm_nonneg _)

/-- Injectivity and symmetry yield dense range in the original closed cusp Hilbert space. -/
theorem denseRange : DenseRange (restriction χ hInv) :=
  ResolventOperator.dense_domain (restriction χ hInv) (injective χ hInv) (symmetric χ hInv)

include hInv in
/-- Density of the actual cuspidal form intersection is a consequence, not an assumption. -/
theorem form_denseRange : DenseRange (CuspidalFormDomain.cuspidalInclusion χ) := by
  apply (denseRange χ hInv).mono
  rintro _ ⟨f, rfl⟩
  exact ⟨formSolution χ hInv f, rfl⟩

end DirichletWeylBound.OriginalCuspidalResolvent
