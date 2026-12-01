module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FrickeEisensteinContinuation
public import LeanEval.DirichletWeyl.WeylBoundDraft.FrickeGamma0

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FrickeEisensteinPairing
open Complex MeasureTheory Set PoincareUnfolding
open EisensteinContinuation EisensteinCoefficientUniform EisensteinCriticalDomain
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma pull_automorphic {F : UpperHalfPlane → ℂ} (hF : IsAutomorphic (χ⁻¹) F) :
    IsAutomorphic χ (fun z => F (FrickeMatrix.W q • z)) := by
  intro g z
  dsimp only
  rw [FrickeGamma0.gamma_smul,hF,FrickeGamma0.nebentypus_gamma,inv_inv]

lemma continuous_spatial (s : ℂ) : Continuous (FrickeEisensteinContinuation.value χ s) :=
  (ContinuedEisensteinCompact.continuous_spatial (χ⁻¹) s).comp
    (continuous_const_smul (FrickeMatrix.W q))

lemma critical_automorphic (hχ : χ^2≠1) (t : ℝ) :
    IsAutomorphic χ (FrickeEisensteinContinuation.value χ (criticalPoint t)) := by
  apply pull_automorphic χ (F:=fun z => continuedE (χ⁻¹) (criticalPoint t) (z.re,z.im))
  intro g z
  exact EisensteinCriticalLine.critical_automorphy (χ⁻¹) t
    (.inr (FrickeEisensteinContinuation.inverse_nonquadratic χ hχ)) g z

/-- The actual compact infinity seed paired with the original cusp-zero Eisenstein function. -/
def pair (n : ℤ) (φ : ℝ → ℂ) (s : ℂ) : ℂ :=
  ∫ z in cuspStrip, conj (PoincareSeries.seed n φ z)*FrickeEisensteinContinuation.value χ s z

lemma analytic_pair_on (hχ : χ^2≠1) (n : ℤ) (φ : ℝ → ℂ) (hφ : Continuous φ)
    {a b : ℝ} (ha : 0<a) (hs : Function.support φ ⊆ Icc a b)
    {D : Set ℂ} (hD : IsOpen D) (hpre : ContinuousOn (prefactor (χ⁻¹)) D)
    (hA : ∀ p : ℝ × ℝ, 0<p.2 → AnalyticOnNhd ℂ (fun s => continuedE (χ⁻¹) s p) D) :
    AnalyticOnNhd ℂ (pair χ n φ) D := by
  unfold pair
  apply ComplexIntegralHolomorphy.analyticOnNhd_integral
    (fun (s : ℂ) (z : UpperHalfPlane) => conj (PoincareSeries.seed n φ z)*FrickeEisensteinContinuation.value χ s z)
    (fun s => ((PoincareSeries.continuous_seed n φ hφ).star.mul (continuous_spatial χ s)).aestronglyMeasurable) hD
  · exact ae_of_all _ (fun z => (analyticOnNhd_const.mul
      (hA ((FrickeMatrix.W q • z).re,(FrickeMatrix.W q • z).im)
        (FrickeMatrix.W q • z).im_pos)).differentiableOn)
  · intro K hK hKD
    obtain ⟨B,hB,hbound⟩ := CompactContinuedEisenstein.compact_bound (χ⁻¹)
      (FrickeEisensteinContinuation.inverse_nonquadratic χ hχ) hK (hpre.mono hKD)
      ((isCompact_compactStrip (b:=b) ha).image (continuous_const_smul (FrickeMatrix.W q)))
    refine ⟨fun z => ‖PoincareSeries.seed n φ z‖*B,
      (ContinuedEisensteinCompact.integrable_seed n φ hφ ha hs).norm.mul_const B,?_⟩
    filter_upwards [ae_restrict_mem measurableSet_cuspStrip] with z hz s hsz
    rw [norm_mul,norm_conj]
    by_cases hzero : φ z.im=0
    · simp [PoincareSeries.seed,hzero]
    · exact mul_le_mul_of_nonneg_left (hbound s hsz (FrickeMatrix.W q • z)
        ⟨z,⟨⟨hz.1,hz.2.le⟩,hs hzero⟩,rfl⟩) (norm_nonneg _)

lemma analytic_pair_spectral (hχ : χ^2≠1) (n : ℤ) (φ : ℝ → ℂ) (hφ : Continuous φ)
    {a b : ℝ} (ha : 0<a) (hs : Function.support φ ⊆ Icc a b) :
    AnalyticOnNhd ℂ (pair χ n φ) spectralDomain :=
  analytic_pair_on χ hχ n φ hφ ha hs isOpen_spectralDomain (continuousOn_prefactor (χ⁻¹))
    (fun _ hp => ContinuedEisensteinCompact.analytic_spectral (χ⁻¹)
      (FrickeEisensteinContinuation.inverse_nonquadratic χ hχ) hp)

lemma analytic_pair_good (hχ : χ^2≠1) (n : ℤ) (φ : ℝ → ℂ) (hφ : Continuous φ)
    {a b : ℝ} (ha : 0<a) (hs : Function.support φ ⊆ Icc a b) :
    AnalyticOnNhd ℂ (pair χ n φ) (goodDomain (χ⁻¹)) :=
  analytic_pair_on χ hχ n φ hφ ha hs (isOpen_goodDomain (χ⁻¹))
    (EisensteinCriticalLine.continuousOn_prefactor_good (χ⁻¹))
    (fun _ hp => EisensteinCriticalLine.analyticOnNhd_continuedE_good (χ⁻¹) hp)

end DirichletWeylBound.FrickeEisensteinPairing
