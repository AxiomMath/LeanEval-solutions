module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspColumnCompactIntegral

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspColumnIntegralPair
open Classical Complex UpperHalfPlane Set MeasureTheory
open AllCuspLogPackets AllCuspNormalizedContinuation EisensteinCriticalDomain CompactSmoothL2Tests
open AllCuspColumnSeedPair WeightedGradientL2 EffectiveNebentypus
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma integrable_product (j : SingularCusp χ) (a : space) (ha : 0∉tsupport a.val) (φ : SmoothSeed) :
    Integrable (fun p : ℍ×ℝ=>conj (φ.val p.1)*(a.val p.2*column χ j p.1 (criticalPoint p.2))) := by
  have hc : Continuous (fun p : ℍ×ℝ=>conj (φ.val p.1)*(a.val p.2*column χ j p.1 (criticalPoint p.2))) :=
    ((continuous_seed φ).comp continuous_fst).star.mul
      (AllCuspColumnCompactIntegral.continuous_amplitude χ j a ha)
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact ((compact_seed φ).prod (compact a))
  intro p hp
  constructor
  · apply subset_tsupport (fun z : ℍ=>φ.val z)
    intro hz
    apply hp
    simp only [hz,map_zero,zero_mul]
  · apply subset_tsupport a.val
    intro ht
    apply hp
    simp only [ht,zero_mul,mul_zero]

/-- Actual compact angular/seed integrals can be interchanged absolutely. -/
lemma seed_pair (j : SingularCusp χ) (a : space) (ha : 0∉tsupport a.val) (φ : SmoothSeed) :
    (∫ z : ℍ,conj (φ.val z)*AllCuspColumnCompactIntegral.value χ j a z)=
      ∫ t : ℝ,a.val t*AllCuspColumnSeedPair.pair χ j φ (criticalPoint t) := by
  calc
    _=∫ z : ℍ,∫ t : ℝ,conj (φ.val z)*(a.val t*column χ j z (criticalPoint t)) := by
      unfold AllCuspColumnCompactIntegral.value
      apply integral_congr_ae
      filter_upwards [] with z
      rw [integral_const_mul]
    _=∫ t : ℝ,∫ z : ℍ,conj (φ.val z)*(a.val t*column χ j z (criticalPoint t)) :=
      integral_integral_swap (integrable_product χ j a ha φ)
    _=_ := by
      apply integral_congr_ae
      filter_upwards [] with t
      unfold AllCuspColumnSeedPair.pair
      rw [←integral_const_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun z=>by ring)

/-- Exact genuine full-group Poincare test of the compact column integral, without assuming that
this integral is already the L2 wave. All integrability comes from the original compact seed. -/
lemma original_pair (j : SingularCusp χ) (a : space) (ha : 0∉tsupport a.val) (φ : SmoothSeed) :
    IntegrableOn (fun z : ℍ=>conj (WeightedCompactPoincare.wseries (character χ) φ.val z)*
      AllCuspColumnCompactIntegral.value χ j a z) (HyperbolicQuotient.gamma0Domain q) ∧
    (∫ z in HyperbolicQuotient.gamma0Domain q,
      conj (WeightedCompactPoincare.wseries (character χ) φ.val z)*AllCuspColumnCompactIntegral.value χ j a z)=
        ∫ t : ℝ,a.val t*AllCuspColumnSeedPair.pair χ j φ (criticalPoint t) := by
  have hi : Integrable (fun z : ℍ=>φ.val z*conj (AllCuspColumnCompactIntegral.value χ j a z)) :=
    ((continuous_seed φ).mul (AllCuspColumnCompactIntegral.continuous_value χ j a ha).star).integrable_of_hasCompactSupport
      (compact_seed φ).mul_right
  have h := OriginalL2Unfolding.weighted_unfold_of_integrable (character χ) (norm_character χ) φ.val
    (AllCuspColumnCompactIntegral.value χ j a) (AllCuspColumnCompactIntegral.automorphic χ j a) hi
  constructor
  · have hc := Complex.conjCLE.toContinuousLinearMap.integrable_comp h.1
    change Integrable (fun z=>conj (WeightedCompactPoincare.wseries (character χ) φ.val z*
      conj (AllCuspColumnCompactIntegral.value χ j a z)))
      (volume.restrict (HyperbolicQuotient.gamma0Domain q)) at hc
    simpa only [map_mul,conj_conj,IntegrableOn] using hc
  · have he := congrArg conj h.2
    rw [←integral_conj,←integral_conj] at he
    simp only [map_mul,conj_conj] at he
    exact he.trans (seed_pair χ j a ha φ)

end DirichletWeylBound.AllCuspColumnIntegralPair
