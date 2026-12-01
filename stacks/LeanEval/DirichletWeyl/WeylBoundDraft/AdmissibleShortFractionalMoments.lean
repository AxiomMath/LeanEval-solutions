module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortTest
public import LeanEval.DirichletWeyl.WeylBoundDraft.ScaledFractionalMoment

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortFractionalMoments
open Complex MeasureTheory

/-- Uniform genuine fractional moments retain the exact correction and all reciprocal-cosh tails. -/
theorem exists_bound : ∃C : ℝ,0<C ∧ ∀T Δ s : ℝ,1≤Δ → Δ≤T → 0≤s → s≤2 →
    Integrable (fun t : ℝ => ‖AdmissibleShortTest.test T Δ (t:ℂ)‖*(1+|t|)^s) ∧
      (∫t : ℝ,‖AdmissibleShortTest.test T Δ (t:ℂ)‖*(1+|t|)^s)≤C*Δ*T^s := by
  obtain ⟨A,hA,ha⟩ := AdmissibleShortTest.exists_weighted_moment 0
  obtain ⟨B,hB,hb⟩ := AdmissibleShortTest.exists_weighted_moment 2
  refine ⟨A+B,add_pos hA hB,?_⟩
  intro T Δ s hΔ hDT hs hs2
  have hT : 0<T := zero_lt_one.trans_le (hΔ.trans hDT)
  have hT2 : T^2≠0 := pow_ne_zero 2 hT.ne'
  obtain ⟨hi0,hb0⟩ := ha T Δ hΔ hDT
  simp only [pow_zero,one_mul,mul_one] at hi0 hb0
  obtain ⟨hi2,hb2⟩ := hb T Δ hΔ hDT
  let f := fun t : ℝ => ‖AdmissibleShortTest.test T Δ (t:ℂ)‖
  have hp (t : ℝ) : f t*(1+|t|)^s≤T^s*(f t+((1+|t|)^2*f t)/T^2) := by
    have H := mul_le_mul_of_nonneg_left
      (ScaledFractionalMoment.scaled_bound (by positivity : 0≤1+|t|) hT hs hs2) (norm_nonneg (AdmissibleShortTest.test T Δ (t:ℂ)))
    exact H.trans_eq (by dsimp [f];ring)
  have hm : Integrable (fun t : ℝ => T^s*(f t+((1+|t|)^2*f t)/T^2)) :=
    (hi0.add (hi2.div_const _)).const_mul _
  have hc : Continuous (fun t : ℝ => f t*(1+|t|)^s) := by
    exact (AdmissibleShortTest.continuous_real T Δ).norm.mul
      ((by fun_prop : Continuous (fun t : ℝ => 1+|t|)).rpow_const (fun t => Or.inl (by positivity)))
  have hi : Integrable (fun t : ℝ => f t*(1+|t|)^s) := hm.mono' hc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => by rw [Real.norm_of_nonneg (by dsimp [f];positivity)];exact hp t)
  refine ⟨hi,?_⟩
  calc
    _ ≤ ∫t : ℝ,T^s*(f t+((1+|t|)^2*f t)/T^2) := integral_mono hi hm hp
    _ = T^s*((∫t : ℝ,f t)+(∫t : ℝ,(1+|t|)^2*f t)/T^2) := by
      rw [integral_const_mul,integral_add hi0 (hi2.div_const _),integral_div]
    _ ≤ T^s*(A*Δ+(B*Δ*T^2)/T^2) := by gcongr
    _ = (A+B)*Δ*T^s := by rw [mul_div_cancel_right₀ _ hT2];ring

end DirichletWeylBound.AdmissibleShortFractionalMoments
