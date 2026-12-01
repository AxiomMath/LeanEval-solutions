module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspBandFormBound

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CuspidalClosedBand
open MeasureTheory CuspBandRestriction CuspBandPoincare CuspBandFormBound CuspHorizontalPoincare
open CompactQuotientL2 RationalCuspAtlas WeightedGradientL2 WeightedTestForm
open EffectiveNebentypus HyperbolicQuotient AutomorphicClosedForm AutomorphicDirichletForm
open Filter
open scoped ENNReal Topology
variable {q : ℕ} [NeZero q]

/-- Finite-band mass is continuous in the original quotient L² norm. -/
theorem continuous_mass (χ : DirichletCharacter ℂ q) {b : ℝ} (hb : 1 ≤ b) : Continuous (mass χ hb) := by
  apply continuous_finsetSum
  intro i _
  exact (restriction χ (matrix i) zero_lt_one hb).continuous.norm.pow 2

/-- Singular mean error is continuous in the original quotient L² norm. -/
theorem continuous_meanError (χ : DirichletCharacter ℂ q) {b : ℝ} (hb : 1 ≤ b) :
    Continuous (meanError χ hb) := by
  classical
  apply continuous_finsetSum
  intro i _
  unfold error
  split_ifs
  · exact (CuspMeanL2.averaging χ (matrix i) zero_lt_one hb).continuous.norm.pow 2
  · exact continuous_const

/-- The unchanged AEZeroMode condition annihilates exactly the singular mean errors. -/
theorem meanError_zero (χ : DirichletCharacter ℂ q) {b : ℝ} (hb : 1 ≤ b)
    (f : DomainL2 q) (hf : f ∈ CuspidalZeroModeClosed.closedSubmodule χ) : meanError χ hb f = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro i _
  unfold error
  split_ifs with hi
  · rw [CuspMeanL2.averaging_zero χ f hf i hi zero_lt_one hb]
    simp
  · rfl

omit [NeZero q] in
/-- Every vector of the ORIGINAL closed form has actual test approximants whose values and
actual dxdy gradients converge simultaneously. No zero-mode property is required of the tests. -/
theorem exists_tests (χ : DirichletCharacter ℂ q)
    (u : FormDomain (character χ) (norm_character χ)) :
    ∃ s : ℕ → NebentypusDirichletForm.TestDomain χ,
      Tendsto (fun n => (s n).val) atTop (𝓝 (inclusion (character χ) (norm_character χ) u)) ∧
        Tendsto (fun n => domainGradient (character χ) (norm_character χ) (s n)) atTop
          (𝓝 (closedGradient (character χ) (norm_character χ) u)) := by
  obtain ⟨s, hs⟩ := ClosedGradientGraph.exists_core_sequence
    (testDomain (character χ) (norm_character χ))
    (domainGradient (character χ) (norm_character χ)) u
  refine ⟨s, ?_, ?_⟩
  · exact ClosedGradientGraph.first.continuous.continuousAt.tendsto.comp hs
  · exact ClosedGradientGraph.second.continuous.continuousAt.tendsto.comp hs

/-- Genuine finite-band Poincaré for the ORIGINAL closed-gradient domain and the unchanged
closed AE-zero-mode Hilbert subspace. This is a graph-limit theorem, not a smaller core closure. -/
theorem band_bound (χ : DirichletCharacter ℂ q)
    (u : FormDomain (character χ) (norm_character χ))
    (hu : inclusion (character χ) (norm_character χ) u ∈ CuspidalZeroModeClosed.closedSubmodule χ)
    {b : ℝ} (hb : 1 ≤ b) :
    mass χ hb (inclusion (character χ) (norm_character χ) u) ≤
      (2 * atlasConstant χ) * ‖closedGradient (character χ) (norm_character χ) u‖ ^ 2 := by
  obtain ⟨s, hv, hg⟩ := exists_tests χ u
  have hm := (continuous_meanError χ hb).continuousAt.tendsto.comp hv
  rw [meanError_zero χ hb _ hu] at hm
  have hl := (continuous_mass χ hb).continuousAt.tendsto.comp hv
  have hr := ((hg.norm.pow 2).const_mul (2 * atlasConstant χ)).add (hm.const_mul 2)
  have h := le_of_tendsto_of_tendsto hl hr (Eventually.of_forall (fun n => test_bound χ (s n) hb))
  simpa only [mul_zero, add_zero, Function.comp_apply] using! h

end DirichletWeylBound.CuspidalClosedBand
