module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FrickeOrientedMoment

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FrickeOrientedTransfer
open Complex MeasureTheory ActualFrickeDensity

/-- Exact conductor loss in the finite interval transfer, including quadratic t=0.
Local integrability is proved, so no extra integrability premise is needed. -/
theorem integral_transfer (η : ℝ) (hη : 0<η) :
    ∃ C : ℝ, 0<C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (a b U : ℝ), a≤b → 0≤U → (∀ t∈Set.Icc a b, |t|≤U) →
      (∫ t in a..b, weightedSixth q (χ⁻¹) t) ≤
        C*(q:ℝ)*((q:ℝ)*(1+U))^η*(∫ t in a..b, FrickeOrientedMoment.naturalSixth χ t) := by
  obtain ⟨c,hc,hlower⟩ := regular_lower_bound η hη
  refine ⟨1/c,by positivity,?_⟩
  intro q _ χ a b U hab hU hheight
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have hlow (t : ℝ) : (c/(q:ℝ))*((q:ℝ)*(1+|t|))^(-η)*eisensteinWeight t≤regularDensity χ t := by
    simpa only [Real.rpow_neg_one,div_eq_mul_inv] using hlower q χ t
  have h := PrimitiveEisensteinDensity.integral_comparison_of_lower hη (div_pos hc hq)
    (regularDensity χ) (continuous_regular χ) hlow
    (fun t => ‖(χ⁻¹).LFunction (1/2+I*t)‖^6) (Submission.AnalyticBasics.continuous_sixth_power (χ⁻¹))
    a b U hab hU hheight (fun _ _ => by positivity)
  rw [integral_mul_eq] at h
  apply h.trans_eq
  rw [one_div_div]
  unfold FrickeOrientedMoment.naturalSixth CompletedKernel.centralPoint
  ring

end DirichletWeylBound.FrickeOrientedTransfer
