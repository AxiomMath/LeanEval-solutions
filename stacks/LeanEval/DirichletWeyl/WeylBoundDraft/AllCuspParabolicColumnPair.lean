module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspCriticalColumnPair
public import LeanEval.DirichletWeyl.WeylBoundDraft.PoincareUnfolding

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspParabolicColumnPair
open Classical Complex UpperHalfPlane Set MeasureTheory
open AllCuspLogPackets AllCuspNormalizedContinuation AllCuspColumnDomain AllCuspColumnSpatial
open PoincareUnfolding
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- Literal pairing of the actual parabolic seed with the original normalized cusp column. -/
def pair (j : SingularCusp χ) (n : ℤ) (φ : ℝ→ℂ) (s : ℂ) : ℂ :=
  ∫ z in cuspStrip,conj (PoincareSeries.seed n φ z)*column χ j z s

lemma integrable_seed (n : ℤ) (φ : ℝ→ℂ) (hφ : Continuous φ)
    {a b : ℝ} (ha : 0<a) (hs : Function.support φ⊆Icc a b) :
    IntegrableOn (PoincareSeries.seed n φ) cuspStrip := by
  have hi := seedPair_integrable_cuspStrip n φ (fun _=>1) hφ continuous_const ha hs
  change Integrable (fun z=>PoincareSeries.seed n φ z*conj (1:ℂ)) (volume.restrict cuspStrip) at hi
  simpa only [map_one,mul_one,IntegrableOn] using hi

lemma integrable_pair (j : SingularCusp χ) (n : ℤ) (φ : ℝ→ℂ) (hφ : Continuous φ)
    {a b : ℝ} (ha : 0<a) (hs : Function.support φ⊆Icc a b) (s : ℂ) :
    IntegrableOn (fun z=>conj (PoincareSeries.seed n φ z)*column χ j z s) cuspStrip := by
  have h := seedPair_integrable_cuspStrip n φ (fun z=>column χ j z s) hφ
    (continuous_spatial_column χ j s) ha hs
  have hc := Complex.conjCLE.toContinuousLinearMap.integrable_comp h
  change Integrable (fun z=>conj (PoincareSeries.seed n φ z*conj (column χ j z s)))
    (volume.restrict cuspStrip) at hc
  simpa only [map_mul,conj_conj,IntegrableOn] using hc

lemma analytic_pair (j : SingularCusp χ) (n : ℤ) (φ : ℝ→ℂ) (hφ : Continuous φ)
    {a b : ℝ} (ha : 0<a) (hs : Function.support φ⊆Icc a b) :
    AnalyticOnNhd ℂ (pair χ j n φ) (domain q) := by
  unfold pair
  apply ComplexIntegralHolomorphy.analyticOnNhd_integral
    (fun (s : ℂ) (z : ℍ)=>conj (PoincareSeries.seed n φ z)*column χ j z s)
    (fun s=>((PoincareSeries.continuous_seed n φ hφ).star.mul
      (continuous_spatial_column χ j s)).aestronglyMeasurable)
    (isOpen_domain q)
  · exact ae_of_all _ (fun z=>(analyticOnNhd_const.mul
      (fun s hs=>analyticAt_column χ j z hs)).differentiableOn)
  · intro S hS hSD
    obtain ⟨C,hC,hbound⟩ := compact_bound χ j (isCompact_compactStrip ha) hS hSD
    refine ⟨fun z : ℍ=>‖PoincareSeries.seed n φ z‖*C,
      (integrable_seed n φ hφ ha hs).norm.mul_const C,?_⟩
    filter_upwards [ae_restrict_mem measurableSet_cuspStrip] with z hz s hsS
    rw [norm_mul,norm_conj]
    by_cases hp : φ z.im=0
    · simp [PoincareSeries.seed,hp]
    · exact mul_le_mul_of_nonneg_left
        (hbound z ⟨⟨hz.1,hz.2.le⟩,hs hp⟩ s hsS) (norm_nonneg _)

lemma continuousAt_pair (j : SingularCusp χ) (n : ℤ) (φ : ℝ→ℂ) (hφ : Continuous φ)
    {a b : ℝ} (ha : 0<a) (hs : Function.support φ⊆Icc a b) (t : ℝ) (ht : t≠0) :
    ContinuousAt (fun u=>pair χ j n φ (EisensteinCriticalDomain.criticalPoint u)) t :=
  ((analytic_pair χ j n φ hφ ha hs) _
    (AllCuspCriticalColumnPair.critical_mem t ht)).continuousAt.comp
      (by unfold EisensteinCriticalDomain.criticalPoint;fun_prop)

end DirichletWeylBound.AllCuspParabolicColumnPair
