module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FrickeCuspCoordinates
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalFricke
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalCuspCommonPeriod
public import LeanEval.DirichletWeyl.WeylBoundDraft.AffinePeriodicZeroMean
public import LeanEval.DirichletWeyl.WeylBoundDraft.FinitePeriodicZeroMean

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FrickeCuspidal
open MeasureTheory CompactQuotientL2 CuspidalZeroMode CuspidalZeroModeClosed
open FrickeDomainMass CuspTailEnergy CuspNebentypus HyperbolicQuotient EffectiveNebentypus
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- Every actual Fricke cusp slice has a genuine positive integer period and vanishing period mean. -/
lemma period_zero (F : DomainL2 q) (hF : F ∈ closedSubmodule χ) (σ : KloostermanCosets.SL2) :
    ∀ᵐ y ∂volume.restrict (Set.Ioi (0:ℝ)), ∃ k : ℕ, 0<k ∧
      Function.Periodic (slice (q := q) (transformed χ F) σ y) (k:ℝ) ∧
      (∀ a b, IntervalIntegrable (slice (q := q) (transformed χ F) σ y) volume a b) ∧
      (∫ x in (0:ℝ)..(k:ℝ), slice (q := q) (transformed χ F) σ y x)=0 := by
  obtain ⟨δ,A,B,b,hA,hB,h⟩ := FrickeCuspCoordinates.exists_affine (q := q) σ
  have ha : 0<(A:ℝ)/(B:ℝ) := div_pos (by exact_mod_cast hA) (by exact_mod_cast hB)
  filter_upwards [AffinePeriodicZeroMean.ae_mul ha (OriginalCuspCommonPeriod.ae_period_zero χ F hF δ),
    ae_restrict_mem measurableSet_Ioi] with y hy hypos
  have he : slice (q := q) (transformed χ F) σ y=
      fun x => slice (q := q) (representative χ F) δ ((A:ℝ)/B*y) ((A:ℝ)/B*x+b) := by
    funext x
    exact congrArg (representative χ F) (h x y hypos)
  rw [he]
  exact ⟨B*OriginalCuspCommonPeriod.period q,Nat.mul_pos hB OriginalCuspCommonPeriod.period_pos,
    AffinePeriodicZeroMean.periodic hB hy.1 b,
    AffinePeriodicZeroMean.intervalIntegrable hy.2.1 ha.ne' b,
    AffinePeriodicZeroMean.integral_zero hA hB hy.1 hy.2.1 hy.2.2 b⟩

lemma transformed_zero (F : DomainL2 q) (hF : F ∈ closedSubmodule χ) :
    AEZeroMode (χ⁻¹) (transformed χ F) := by
  intro i hs
  filter_upwards [period_zero χ F hF (RationalCuspAtlas.matrix i),
    ae_restrict_mem measurableSet_Ioi] with y hy hypos
  obtain ⟨N,hN,_hp,hi,hz⟩ := hy
  have hp : Function.Periodic (slice (q := q) (transformed χ F) (RationalCuspAtlas.matrix i) y) 1 := by
    apply OriginalAllCuspZeroMode.slice_periodic (χ⁻¹) _ _ hs hypos
    intro γ z
    rw [←gamma0Projection_smul,transformed_automorphic,character_projection]
  refine ⟨(intervalIntegrable_iff_integrableOn_Ico_of_le (by norm_num)).mp (hi 0 1),?_⟩
  have hh := FinitePeriodicZeroMean.unit_mean hp hi hN hz
  rwa [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),←integral_Ico_eq_integral_Ioc] at hh

/-- Genuine opposite-character original cuspidal preservation, with no cusp-invariance premise. -/
lemma preserves (F : DomainL2 q) (hF : F ∈ closedSubmodule χ) :
    OriginalFricke.operator χ F ∈ closedSubmodule (χ⁻¹) := by
  apply (mem_closed_iff (χ⁻¹) _).mpr
  apply (aeZeroMode_congr (χ⁻¹) (measurable_representative (χ⁻¹) _)
    (measurable_transformed χ F) (OriginalFricke.operator_representative χ F)).mpr
  exact transformed_zero χ F hF

end DirichletWeylBound.FrickeCuspidal
