module

public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinCriticalLine
public import LeanEval.DirichletWeyl.WeylBoundDraft.ComplexIntegralHolomorphy
public import LeanEval.DirichletWeyl.WeylBoundDraft.PoincareUnfolding

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ContinuedEisensteinCompact
open Complex MeasureTheory Filter Set PoincareUnfolding
open EisensteinContinuation EisensteinNonzeroContinuation EisensteinCoefficientUniform
open EisensteinCriticalDomain EisensteinCriticalLine EisensteinContinuedLaplacian
open scoped Topology ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2 ≠ 1)

include hχ in
lemma continuedE_eq (s : ℂ) (p : ℝ × ℝ) :
    continuedE χ s p = (p.2:ℂ)^s + nonzeroPart χ s p := by
  simp only [continuedE,constantTerm,scatteringFactor_nonquadratic χ hχ,zero_mul,add_zero]

/-- Actual spatial continuity holds for every spectral parameter, including values outside the analytic domain. -/
lemma continuous_spatial (s : ℂ) :
    Continuous (fun z : UpperHalfPlane => continuedE χ s (z.re,z.im)) := by
  exact (contDiffOn_continuedE χ s).continuousOn.comp_continuous
    (UpperHalfPlane.continuous_re.prodMk UpperHalfPlane.continuous_im) (fun z => z.im_pos)

include hχ in
/-- Nonquadraticity removes the secondary constant term, including its apparent pole at one. -/
lemma analytic_spectral {p : ℝ × ℝ} (hp : 0<p.2) :
    AnalyticOnNhd ℂ (fun s => continuedE χ s p) spectralDomain := by
  simp only [continuedE_eq χ hχ]
  apply AnalyticOnNhd.add
  · intro s _
    exact (differentiable_id.const_cpow (.inl (Complex.ofReal_ne_zero.mpr hp.ne'))).analyticAt s
  · exact analyticOnNhd_nonzeroPart χ hp

include hχ in
/-- A compact spectral set with continuous actual prefactor controls the full continued series on every positive height band. -/
lemma compact_bound {K : Set ℂ} (hK : IsCompact K)
    (hpre : ContinuousOn (prefactor χ) K) {a b : ℝ} (ha : 0<a) :
    ∃ B : ℝ, 0≤B ∧ ∀ s∈K, ∀ p : ℝ × ℝ, p.2∈Icc a b → ‖continuedE χ s p‖≤B := by
  obtain ⟨M,hM,hbound⟩ := EisensteinFourierJetBounds.compact_majorant χ hK hpre (b:=b) ha
  have hc : ContinuousOn (fun v : ℂ × ℝ => (v.2:ℂ)^v.1) (K ×ˢ Icc a b) := by
    apply ContinuousOn.cpow (by fun_prop) (by fun_prop)
    intro v hv
    exact Complex.ofReal_mem_slitPlane.mpr (ha.trans_le hv.2.1)
  obtain ⟨C,hC⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn hc
  refine ⟨max C 0 + max (∑' n, M n) 0,by positivity,?_⟩
  intro s hs p hp
  rw [continuedE_eq χ hχ,nonzeroPart_eq_sumJet χ s p (ha.trans_le hp.1)]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · exact (hC (s,p.2) ⟨hs,hp⟩).trans (le_max_left _ _)
  · have hsum := summable_norm_jet χ s 0 p (ha.trans_le hp.1)
    exact (norm_tsum_le_tsum_norm hsum).trans ((hsum.tsum_le_tsum
      (fun n => hbound n s hs p hp 0) hM).trans (le_max_left _ _))

/-- The actual compact seed defines the continued Eisenstein pairing. -/
def pair (n : ℤ) (φ : ℝ → ℂ) (s : ℂ) : ℂ :=
  ∫ z in cuspStrip, conj (PoincareSeries.seed n φ z)*continuedE χ s (z.re,z.im)

lemma integrable_seed (n : ℤ) (φ : ℝ → ℂ) (hφ : Continuous φ)
    {a b : ℝ} (ha : 0<a) (hs : Function.support φ ⊆ Icc a b) :
    IntegrableOn (PoincareSeries.seed n φ) cuspStrip := by
  have h := seedPair_integrable_cuspStrip n φ (fun _ => 1) hφ continuous_const ha hs
  have he : seedPair n φ (fun _ => 1) = PoincareSeries.seed n φ := by
    funext z
    simp [seedPair]
  rw [he] at h
  exact h

include hχ in
/-- Genuine compact-seed integral holomorphy, with every majorant derived from the actual Fourier series. -/
lemma analytic_pair_on (n : ℤ) (φ : ℝ → ℂ) (hφ : Continuous φ)
    {a b : ℝ} (ha : 0<a) (hs : Function.support φ ⊆ Icc a b)
    {D : Set ℂ} (hD : IsOpen D) (hpre : ContinuousOn (prefactor χ) D)
    (hA : ∀ p : ℝ × ℝ, 0<p.2 → AnalyticOnNhd ℂ (fun s => continuedE χ s p) D) :
    AnalyticOnNhd ℂ (pair χ n φ) D := by
  change AnalyticOnNhd ℂ (fun s => ∫ z in cuspStrip,
    conj (PoincareSeries.seed n φ z)*continuedE χ s (z.re,z.im)) D
  apply ComplexIntegralHolomorphy.analyticOnNhd_integral
    (fun (s : ℂ) (z : UpperHalfPlane) => conj (PoincareSeries.seed n φ z)*continuedE χ s (z.re,z.im))
    (fun s => ((PoincareSeries.continuous_seed n φ hφ).star.mul (continuous_spatial χ s)).aestronglyMeasurable) hD
  · exact ae_of_all _ (fun z => (analyticOnNhd_const.mul (hA (z.re,z.im) z.im_pos)).differentiableOn)
  · intro K hK hKD
    obtain ⟨B,hB,hbound⟩ := compact_bound χ hχ hK (hpre.mono hKD) (b:=b) ha
    refine ⟨fun z => ‖PoincareSeries.seed n φ z‖*B,(integrable_seed n φ hφ ha hs).norm.mul_const B,?_⟩
    filter_upwards [ae_restrict_mem measurableSet_cuspStrip] with z hz s hsz
    rw [norm_mul,norm_conj]
    by_cases hzero : φ z.im=0
    · simp [PoincareSeries.seed,hzero]
    · exact mul_le_mul_of_nonneg_left (hbound s hsz (z.re,z.im) (hs hzero)) (norm_nonneg _)

include hχ in
lemma analytic_pair_spectral (n : ℤ) (φ : ℝ → ℂ) (hφ : Continuous φ)
    {a b : ℝ} (ha : 0<a) (hs : Function.support φ ⊆ Icc a b) :
    AnalyticOnNhd ℂ (pair χ n φ) spectralDomain :=
  analytic_pair_on χ hχ n φ hφ ha hs isOpen_spectralDomain (continuousOn_prefactor χ)
    (fun _ hp => analytic_spectral χ hχ hp)

include hχ in
lemma analytic_pair_good (n : ℤ) (φ : ℝ → ℂ) (hφ : Continuous φ)
    {a b : ℝ} (ha : 0<a) (hs : Function.support φ ⊆ Icc a b) :
    AnalyticOnNhd ℂ (pair χ n φ) (goodDomain χ) :=
  analytic_pair_on χ hχ n φ hφ ha hs (isOpen_goodDomain χ) (continuousOn_prefactor_good χ)
    (fun _ hp => analyticOnNhd_continuedE_good χ hp)

end DirichletWeylBound.ContinuedEisensteinCompact
