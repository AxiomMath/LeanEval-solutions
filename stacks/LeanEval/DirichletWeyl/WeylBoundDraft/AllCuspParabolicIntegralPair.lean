module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspParabolicColumnPair
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspColumnCompactIntegral

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspParabolicIntegralPair
open Classical Complex UpperHalfPlane Set MeasureTheory
open AllCuspLogPackets AllCuspNormalizedContinuation EisensteinCriticalDomain CompactSmoothL2Tests
open PoincareUnfolding
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma integrable_product (j : SingularCusp χ) (v : space) (hv : 0∉tsupport v.val)
    (n : ℤ) (φ : ℝ→ℂ) (hφ : Continuous φ) {a b : ℝ} (ha : 0<a)
    (hs : Function.support φ⊆Icc a b) :
    Integrable (fun p : ℍ×ℝ=>conj (PoincareSeries.seed n φ p.1)*
      (v.val p.2*column χ j p.1 (criticalPoint p.2))) ((volume.restrict cuspStrip).prod volume) := by
  have hc : Continuous (fun p : ℍ×ℝ=>conj (PoincareSeries.seed n φ p.1)*
      (v.val p.2*column χ j p.1 (criticalPoint p.2))) :=
    ((PoincareSeries.continuous_seed n φ hφ).comp continuous_fst).star.mul
      (AllCuspColumnCompactIntegral.continuous_amplitude χ j v hv)
  have hi := hc.continuousOn.integrableOn_compact (μ:=volume)
    ((isCompact_compactStrip (b:=b) ha).prod (compact v))
  have hi' : IntegrableOn (fun p : ℍ×ℝ=>conj (PoincareSeries.seed n φ p.1)*
      (v.val p.2*column χ j p.1 (criticalPoint p.2))) (cuspStrip×ˢuniv) := by
    apply hi.of_forall_sdiff_eq_zero (measurableSet_cuspStrip.prod MeasurableSet.univ)
    intro p hp
    by_cases ht : p.2∈tsupport v.val
    · have hz : φ p.1.im=0 := by
        by_contra hn
        exact hp.2 ⟨⟨⟨hp.1.1.1,hp.1.1.2.le⟩,hs hn⟩,ht⟩
      simp [PoincareSeries.seed,hz]
    · simp [image_eq_zero_of_notMem_tsupport ht]
  simpa only [IntegrableOn,Measure.volume_eq_prod,←Measure.prod_restrict,
    Measure.restrict_univ] using hi'

lemma seed_pair (j : SingularCusp χ) (v : space) (hv : 0∉tsupport v.val)
    (n : ℤ) (φ : ℝ→ℂ) (hφ : Continuous φ) {a b : ℝ} (ha : 0<a)
    (hs : Function.support φ⊆Icc a b) :
    (∫z in cuspStrip,conj (PoincareSeries.seed n φ z)*AllCuspColumnCompactIntegral.value χ j v z)=
      ∫t : ℝ,v.val t*AllCuspParabolicColumnPair.pair χ j n φ (criticalPoint t) := by
  calc
    _=∫z in cuspStrip,∫t : ℝ,conj (PoincareSeries.seed n φ z)*(v.val t*column χ j z (criticalPoint t)) := by
      unfold AllCuspColumnCompactIntegral.value
      apply integral_congr_ae
      filter_upwards [] with z
      rw [integral_const_mul]
    _=∫t : ℝ,∫z in cuspStrip,conj (PoincareSeries.seed n φ z)*(v.val t*column χ j z (criticalPoint t)) :=
      integral_integral_swap (integrable_product χ j v hv n φ hφ ha hs)
    _=_ := by
      apply integral_congr_ae
      filter_upwards [] with t
      unfold AllCuspParabolicColumnPair.pair
      rw [←integral_const_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun z=>by ring)

lemma original_pair (j : SingularCusp χ) (v : space) (hv : 0∉tsupport v.val)
    (n : ℤ) (φ : ℝ→ℂ) (hφ : Continuous φ) {a b : ℝ} (ha : 0<a)
    (hs : Function.support φ⊆Icc a b) :
    IntegrableOn (fun z=>conj (PoincareSeries.series χ n φ z)*AllCuspColumnCompactIntegral.value χ j v z)
      (HyperbolicQuotient.gamma0Domain q) ∧
    (∫z in HyperbolicQuotient.gamma0Domain q,
      conj (PoincareSeries.series χ n φ z)*AllCuspColumnCompactIntegral.value χ j v z)=
      ∫t : ℝ,v.val t*AllCuspParabolicColumnPair.pair χ j n φ (criticalPoint t) := by
  have hF : IsAutomorphic χ (AllCuspColumnCompactIntegral.value χ j v) := by
    intro g z
    have h := AllCuspColumnCompactIntegral.automorphic χ j v (HyperbolicQuotient.gamma0Projection q g) z
    simpa only [HyperbolicQuotient.gamma0Projection_smul,EffectiveNebentypus.character_projection] using h
  have hc := AllCuspColumnCompactIntegral.continuous_value χ j v hv
  have hi := (compact_seed_poincare_unfolding χ n φ _ hF hφ hc ha hs).1
  constructor
  · have h := Complex.conjCLE.toContinuousLinearMap.integrable_comp hi
    change Integrable (fun z=>conj (PoincareSeries.series χ n φ z*conj (AllCuspColumnCompactIntegral.value χ j v z)))
      (volume.restrict (HyperbolicQuotient.gamma0Domain q)) at h
    simpa only [map_mul,conj_conj,IntegrableOn] using h
  · have he := congrArg conj (compact_seed_unfold_cuspStrip χ n φ _ hF hφ hc ha hs)
    rw [←integral_conj,←integral_conj] at he
    simp only [seedPair,map_mul,conj_conj] at he
    exact he.trans (seed_pair χ j v hv n φ hφ ha hs)

end DirichletWeylBound.AllCuspParabolicIntegralPair
