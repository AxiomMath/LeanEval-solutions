module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspidalCompactCriterion
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspidalCoreCutoff
public import LeanEval.DirichletWeyl.WeylBoundDraft.LocalH1Identification

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CuspidalCompactEmbedding
open CuspidalCompactCriterion CuspidalFormDomain EffectiveNebentypus CuspCompactCore
open LocalClosedH1
open scoped Topology
variable {q : ℕ} [NeZero q]

/-- Actual producer: original closed-gradient localization into genuine compactly supported H1,
then Euclidean Rellich, with the canonical quotient representative retained. -/
theorem exists_restrictions (χ : DirichletCharacter ℂ q) (Y : ℝ) : Nonempty (Restrictions χ Y) := by
  obtain ⟨η,hη,hcompact,hupper,_,hone⟩ := CuspidalCoreCutoff.exists_core_cutoff (q := q) Y
  let c : LocalCutoffSeed.Cutoff := ⟨η,hη,hcompact,hupper⟩
  let j : FormDomain χ →L[ℝ] AutomorphicClosedForm.FormDomain (character χ) (norm_character χ) :=
    ((closedGraph χ).toSubmodule.restrictScalars ℝ).subtypeL
  refine ⟨{
    realPart := (localValue (character χ) (norm_character χ) c Complex.reCLM).comp j
    imagPart := (localValue (character χ) (norm_character χ) c Complex.imCLM).comp j
    compact_real := (compact_localValue (character χ) (norm_character χ) c Complex.reCLM).comp_clm j
    compact_imag := (compact_localValue (character χ) (norm_character χ) c Complex.imCLM).comp_clm j
    real_eq := ?_
    imag_eq := ?_ }⟩
  · intro u
    exact LocalH1Identification.localValue_ae_on χ c Complex.reCLM (coreCover_compact Y).measurableSet hone u.val
  · intro u
    exact LocalH1Identification.localValue_ae_on χ c Complex.imCLM (coreCover_compact Y).measurableSet hone u.val

/-- The ORIGINAL closed-gradient form-domain inclusion, pulled back along the unchanged
closed cuspidal AEZeroMode subspace, is compact. No new core closure replaces either space. -/
theorem compact_inclusion (χ : DirichletCharacter ℂ q) : IsCompactOperator (inclusion χ) :=
  compact_of_restrictions χ (fun Y _ => Classical.choice (exists_restrictions χ Y))

/-- The same compact inclusion with codomain the unchanged closed cuspidal Hilbert space. -/
theorem compact_cuspidalInclusion (χ : DirichletCharacter ℂ q) :
    IsCompactOperator (cuspidalInclusion χ) :=
  (compact_inclusion χ).codRestrict (inclusion_mem χ)
    (CuspidalZeroModeClosed.closedSubmodule χ).isClosed

/-- Every sequence bounded in the original cuspidal graph norm has an L²-convergent
subsequence whose limit remains in the original closed cuspidal space. -/
theorem convergent_subsequence (χ : DirichletCharacter ℂ q) (u : ℕ → FormDomain χ)
    {R : ℝ} (hu : ∀ n, ‖u n‖ ≤ R) :
    ∃ f : CuspidalZeroModeClosed.closedSubmodule χ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Filter.Tendsto (fun n => cuspidalInclusion χ (u (φ n))) Filter.atTop (𝓝 f) := by
  have hc := (compact_cuspidalInclusion χ).isCompact_closure_image_closedBall
    (f := (cuspidalInclusion χ).toLinearMap) R
  obtain ⟨f,_,φ,hφ,hf⟩ := hc.tendsto_subseq (fun n => subset_closure
    ⟨u n,by simpa only [Metric.mem_closedBall,dist_zero_right] using hu n,rfl⟩)
  exact ⟨f,φ,hφ,hf⟩

/-- The subsequence is Cauchy in the ORIGINAL quotient L² metric. -/
theorem cauchy_subsequence (χ : DirichletCharacter ℂ q) (u : ℕ → FormDomain χ)
    {R : ℝ} (hu : ∀ n, ‖u n‖ ≤ R) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ CauchySeq (fun n => inclusion χ (u (φ n))) := by
  obtain ⟨f,φ,hφ,hf⟩ := convergent_subsequence χ u hu
  refine ⟨φ,hφ,?_⟩
  exact ((continuous_subtype_val.tendsto f).comp hf).cauchySeq

end DirichletWeylBound.CuspidalCompactEmbedding
