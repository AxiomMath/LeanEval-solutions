module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspColumnSpatial
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalL2Unfolding
public import LeanEval.DirichletWeyl.WeylBoundDraft.ComplexIntegralHolomorphy

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspColumnSeedPair
open Classical Complex UpperHalfPlane Set MeasureTheory
open WeightedGradientL2 CompactPoincareSeries EffectiveNebentypus
open AllCuspLogPackets AllCuspNormalizedContinuation AllCuspColumnDomain AllCuspColumnSpatial
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma continuous_seed (φ : SmoothSeed) : Continuous (fun z : ℍ=>φ.val z) :=
  φ.property.2.continuous.comp UpperHalfPlane.continuous_coe

lemma compact_seed (φ : SmoothSeed) : HasCompactSupport (fun z : ℍ=>φ.val z) :=
  HasCompactSupport.of_support_subset_isCompact (compact_target φ.property.1)
    (fun _ hz=>subset_tsupport φ.val hz)

/-- The actual compact full-group Poincare seed tested against a literal normalized cusp column. -/
def pair (j : SingularCusp χ) (φ : SmoothSeed) (s : ℂ) : ℂ :=
  ∫ z : ℍ,conj (φ.val z)*column χ j z s

lemma integrable_pair (j : SingularCusp χ) (φ : SmoothSeed) (s : ℂ) :
    Integrable (fun z : ℍ=>conj (φ.val z)*column χ j z s) :=
  ((continuous_seed φ).star.mul (continuous_spatial_column χ j s)).integrable_of_hasCompactSupport
    ((compact_seed φ).comp_left (show conj (0:ℂ)=0 from map_zero _)).mul_right

/-- The true compact-seed coefficient is holomorphic on the actual finite L-denominator domain. -/
lemma analytic_pair (j : SingularCusp χ) (φ : SmoothSeed) :
    AnalyticOnNhd ℂ (pair χ j φ) (domain q) := by
  unfold pair
  apply ComplexIntegralHolomorphy.analyticOnNhd_integral
    (fun (s : ℂ) (z : ℍ)=>conj (φ.val z)*column χ j z s)
    (fun s=>((continuous_seed φ).star.mul (continuous_spatial_column χ j s)).aestronglyMeasurable)
    (isOpen_domain q)
  · exact ae_of_all _ (fun z=>(analyticOnNhd_const.mul (fun s hs=>analyticAt_column χ j z hs)).differentiableOn)
  · intro S hS hSD
    let K : Set ℍ := UpperHalfPlane.coe ⁻¹' tsupport φ.val
    have hK : IsCompact K := compact_target φ.property.1
    obtain ⟨C,hC,hbound⟩ := compact_bound χ j hK hS hSD
    refine ⟨fun z : ℍ=>‖φ.val z‖*C,
      ((continuous_seed φ).integrable_of_hasCompactSupport (compact_seed φ)).norm.mul_const C,?_⟩
    filter_upwards [] with z s hs
    rw [norm_mul,norm_conj]
    by_cases hz : φ.val z=0
    · simp [hz]
    · exact mul_le_mul_of_nonneg_left (hbound z (subset_tsupport φ.val hz) s hs) (norm_nonneg _)

/-- Literal full-group unfolding for the original normalized column; it is not treated as an L2
vector. Its compact seed pair supplies the actual integrability needed by periodization. -/
lemma unfolded (j : SingularCusp χ) (φ : SmoothSeed) (s : ℂ) :
    IntegrableOn (fun z : ℍ=>conj (WeightedCompactPoincare.wseries (character χ) φ.val z)*column χ j z s)
      (HyperbolicQuotient.gamma0Domain q) ∧
    pair χ j φ s=∫ z in HyperbolicQuotient.gamma0Domain q,
      conj (WeightedCompactPoincare.wseries (character χ) φ.val z)*column χ j z s := by
  have hi : Integrable (fun z : ℍ=>φ.val z*conj (column χ j z s)) :=
    ((continuous_seed φ).mul (continuous_spatial_column χ j s).star).integrable_of_hasCompactSupport
      (compact_seed φ).mul_right
  have h := OriginalL2Unfolding.weighted_unfold_of_integrable (character χ) (norm_character χ)
    φ.val (fun z=>column χ j z s) (fun g z=>column_effective χ j g z s) hi
  constructor
  · have hc := Complex.conjCLE.toContinuousLinearMap.integrable_comp h.1
    change Integrable (fun z=>conj (WeightedCompactPoincare.wseries (character χ) φ.val z*
      conj (column χ j z s))) (volume.restrict (HyperbolicQuotient.gamma0Domain q)) at hc
    simpa only [map_mul,conj_conj,IntegrableOn] using hc
  · have he := congrArg conj h.2
    rw [←integral_conj,←integral_conj] at he
    simpa only [map_mul,conj_conj,pair] using he.symm

end DirichletWeylBound.AllCuspColumnSeedPair
