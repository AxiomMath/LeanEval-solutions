module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactUpperHalfPlaneBand
public import LeanEval.DirichletWeyl.WeylBoundDraft.ContinuedEisensteinCompact

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CompactContinuedEisenstein
open Complex Set MeasureTheory EisensteinContinuation EisensteinCoefficientUniform

/-- A true joint bound for the actual continued Eisenstein function on two compact sets. -/
lemma compact_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2≠1)
    {S : Set ℂ} (hS : IsCompact S) (hpre : ContinuousOn (prefactor χ) S)
    {K : Set UpperHalfPlane} (hK : IsCompact K) :
    ∃ B : ℝ, 0≤B ∧ ∀ s∈S, ∀ z∈K, ‖continuedE χ s (z.re,z.im)‖≤B := by
  obtain ⟨a,b,ha,hband⟩ := height_band hK
  obtain ⟨B,hB,hbound⟩ := ContinuedEisensteinCompact.compact_bound χ hχ hS hpre (b:=b) ha
  exact ⟨B,hB,fun s hs z hz => hbound s hs (z.re,z.im) (hband z hz)⟩

/-- Compact-curve Fourier pairings are genuinely holomorphic wherever the actual prefactor is regular. -/
lemma analytic_curve_integral {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2≠1)
    (f : ℝ → UpperHalfPlane) (hf : Continuous f) (n : ℤ)
    {D : Set ℂ} (hD : IsOpen D) (hpre : ContinuousOn (prefactor χ) D)
    (hA : ∀ p : ℝ × ℝ, 0<p.2 → AnalyticOnNhd ℂ (fun s => continuedE χ s p) D) :
    AnalyticOnNhd ℂ (fun s => ∫ x : ℝ in 0..1,
      continuedE χ s ((f x).re,(f x).im)*PoincareFourier.phase (-(n:ℝ)*x)) D := by
  simp only [intervalIntegral.integral_of_le zero_le_one]
  apply ComplexIntegralHolomorphy.analyticOnNhd_integral
    (fun (s : ℂ) (x : ℝ) => continuedE χ s ((f x).re,(f x).im)*PoincareFourier.phase (-(n:ℝ)*x))
    (fun s => (((ContinuedEisensteinCompact.continuous_spatial χ s).comp hf).mul
      (by unfold PoincareFourier.phase; fun_prop)).aestronglyMeasurable) hD
  · exact ae_of_all _ (fun x => ((hA ((f x).re,(f x).im) (f x).im_pos).mul
      analyticOnNhd_const).differentiableOn)
  · intro S hS hSD
    obtain ⟨B,hB,hbound⟩ := compact_bound χ hχ hS (hpre.mono hSD) (isCompact_Icc.image hf)
    refine ⟨fun _ : ℝ => B,((continuous_const : Continuous (fun _ : ℝ => B)).intervalIntegrable 0 1).1,?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx s hs
    simp only [norm_mul,PoincareFourier.norm_phase,mul_one]
    exact hbound s hs (f x) ⟨x,Set.Ioc_subset_Icc_self hx,rfl⟩

end DirichletWeylBound.CompactContinuedEisenstein
