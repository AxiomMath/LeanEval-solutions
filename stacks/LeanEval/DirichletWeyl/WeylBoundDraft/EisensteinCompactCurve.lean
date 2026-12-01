module

public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinCompactFull
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactUpperHalfPlaneBand
public import LeanEval.DirichletWeyl.WeylBoundDraft.ContinuedEisensteinCompact

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.EisensteinCompactCurve
open Complex Set MeasureTheory EisensteinContinuation EisensteinCoefficientUniform
open EisensteinCriticalDomain EisensteinRegularizedContinuation
variable {q : ℕ} [NeZero q]

/-- Compact-curve holomorphy with an actual uniform spatial majorant. -/
lemma analytic_integral (F : ℂ → UpperHalfPlane → ℂ)
    (hF : ∀ s, Continuous (F s)) (f : ℝ → UpperHalfPlane) (hf : Continuous f) (n : ℤ)
    {D : Set ℂ} (hD : IsOpen D) (hA : ∀ z, AnalyticOnNhd ℂ (fun s => F s z) D)
    (hB : ∀ S : Set ℂ, IsCompact S → S ⊆ D → ∀ K : Set UpperHalfPlane, IsCompact K →
      ∃ B : ℝ, 0≤B ∧ ∀ s∈S, ∀ z∈K, ‖F s z‖≤B) :
    AnalyticOnNhd ℂ (fun s => ∫ x : ℝ in 0..1, F s (f x)*PoincareFourier.phase (-(n:ℝ)*x)) D := by
  simp only [intervalIntegral.integral_of_le zero_le_one]
  apply ComplexIntegralHolomorphy.analyticOnNhd_integral
    (fun (s : ℂ) (x : ℝ) => F s (f x)*PoincareFourier.phase (-(n:ℝ)*x))
    (fun s => (((hF s).comp hf).mul (by unfold PoincareFourier.phase; fun_prop)).aestronglyMeasurable) hD
  · exact ae_of_all _ (fun x => ((hA (f x)).mul analyticOnNhd_const).differentiableOn)
  · intro S hS hSD
    obtain ⟨B,hB,hbound⟩ := hB S hS hSD (f '' Icc 0 1) (isCompact_Icc.image hf)
    refine ⟨fun _ : ℝ => B,((continuous_const : Continuous (fun _ : ℝ => B)).intervalIntegrable 0 1).1,?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx s hs
    simp only [norm_mul,PoincareFourier.norm_phase,mul_one]
    exact hbound s hs (f x) ⟨x,Set.Ioc_subset_Icc_self hx,rfl⟩

lemma good (χ : DirichletCharacter ℂ q) (f : ℝ → UpperHalfPlane) (hf : Continuous f) (n : ℤ) :
    AnalyticOnNhd ℂ (fun s => ∫ x : ℝ in 0..1,
      continuedE χ s ((f x).re,(f x).im)*PoincareFourier.phase (-(n:ℝ)*x)) (goodDomain χ) := by
  apply analytic_integral (fun s z => continuedE χ s (z.re,z.im))
    (ContinuedEisensteinCompact.continuous_spatial χ) f hf n (isOpen_goodDomain χ)
    (fun z => EisensteinCriticalLine.analyticOnNhd_continuedE_good χ z.im_pos)
  intro S hS hSD K hK
  obtain ⟨a,b,ha,hband⟩ := CompactContinuedEisenstein.height_band hK
  obtain ⟨B,hB,hbound⟩ := EisensteinCompactFull.good_bound χ hS hSD (b:=b) ha
  exact ⟨B,hB,fun s hs z hz => hbound s hs (z.re,z.im) (hband z hz)⟩

lemma continuous_regularized (χ : DirichletCharacter ℂ q) (s : ℂ) :
    Continuous (fun z : UpperHalfPlane => regularizedE χ s (z.re,z.im)) := by
  by_cases hs : s=1
  · simp only [hs,regularizedE_one]
    exact continuous_const
  · simp only [regularizedE_eq χ hs]
    exact continuous_const.mul (ContinuedEisensteinCompact.continuous_spatial χ s)

lemma regularized (χ : DirichletCharacter ℂ q) (f : ℝ → UpperHalfPlane) (hf : Continuous f) (n : ℤ) :
    AnalyticOnNhd ℂ (fun s => ∫ x : ℝ in 0..1,
      regularizedE χ s ((f x).re,(f x).im)*PoincareFourier.phase (-(n:ℝ)*x)) spectralDomain := by
  apply analytic_integral (fun s z => regularizedE χ s (z.re,z.im))
    (continuous_regularized χ) f hf n isOpen_spectralDomain
    (fun z => analyticOnNhd_regularizedE χ z.im_pos)
  intro S hS hSD K hK
  obtain ⟨a,b,ha,hband⟩ := CompactContinuedEisenstein.height_band hK
  obtain ⟨B,hB,hbound⟩ := EisensteinCompactFull.regularized_bound χ hS hSD (b:=b) ha
  exact ⟨B,hB,fun s hs z hz => hbound s hs (z.re,z.im) (hband z hz)⟩

end DirichletWeylBound.EisensteinCompactCurve
