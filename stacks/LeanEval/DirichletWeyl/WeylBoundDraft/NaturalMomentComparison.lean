module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FrickeOrientedTransfer
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortTest
public import Mathlib.MeasureTheory.Integral.Bochner.Set

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.NaturalMomentComparison
open Complex MeasureTheory Set FrickeOrientedMoment FrickeOrientedTransfer

/-- The literal real scalar contribution in the established oriented spectral trace. -/
def moment {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (h : ℝ → ℝ) : ℝ :=
  ∫ t : ℝ, h t * naturalSixth χ t

lemma interval_le_moment {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (h : ℝ → ℝ) (hh : ∀ t,0≤h t) (hi : Integrable (fun t => h t*naturalSixth χ t))
    (a b c : ℝ) (hab : a≤b) (hc : 0<c) (hlower : ∀ t∈Icc a b,c≤h t) :
    (∫ t in a..b,naturalSixth χ t) ≤ moment χ h/c := by
  have hf := FrickeOrientedMoment.intervalIntegrable χ a b
  have hlocal : c*(∫ t in a..b,naturalSixth χ t) ≤ ∫ t in a..b,h t*naturalSixth χ t := by
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hab (hf.const_mul c) hi.intervalIntegrable
    intro t ht
    exact mul_le_mul_of_nonneg_right (hlower t ht) (FrickeOrientedMoment.nonneg χ t)
  have hglobal : (∫ t in a..b,h t*naturalSixth χ t) ≤ moment χ h := by
    rw [intervalIntegral.integral_of_le hab]
    exact setIntegral_le_integral hi (Filter.Eventually.of_forall fun t =>
      mul_nonneg (hh t) (FrickeOrientedMoment.nonneg χ t))
  apply (le_div_iff₀ hc).mpr
  nlinarith [hlocal.trans hglobal]

/-- Full tested natural contribution controls the exact weighted inverse-character moment. -/
theorem weighted_le_moment (η : ℝ) (hη : 0<η) :
    ∃ C : ℝ,0<C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (h : ℝ → ℝ), (∀ t,0≤h t) → Integrable (fun t=>h t*naturalSixth χ t) →
      ∀ a b U c : ℝ,a≤b → 0≤U → (∀ t∈Icc a b,|t|≤U) →
        0<c → (∀ t∈Icc a b,c≤h t) →
      (∫ t in a..b,weightedSixth q (χ⁻¹) t) ≤
        C*(q:ℝ)*((q:ℝ)*(1+U))^η*(moment χ h/c) := by
  obtain ⟨C,hC,h⟩ := integral_transfer η hη
  refine ⟨C,hC,?_⟩
  intro q inst χ w hw hi a b U c hab hU hheight hc hlower
  exact (h q χ a b U hab hU hheight).trans (mul_le_mul_of_nonneg_left
    (interval_le_moment χ w hw hi a b c hab hc hlower) (by positivity))

/-- LOW test comparison in the actual spectral normalization. -/
theorem low_comparison (η : ℝ) (hη : 0<η) :
    ∃ C : ℝ,0<C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ),1≤T →
      Integrable (fun t : ℝ => (SpectralTest.lowTest T (t:ℂ)).re*naturalSixth χ t) →
      (∫ t in -T..T,weightedSixth q (χ⁻¹) t) ≤
      C*(q:ℝ)*((q:ℝ)*(1+T))^η*T^2*moment χ (fun t => (SpectralTest.lowTest T (t:ℂ)).re) := by
  obtain ⟨C,hC,h⟩ := weighted_le_moment η hη
  refine ⟨C*(4/Real.exp (-1)),by positivity,?_⟩
  intro q inst χ T hT hi
  have hh := h q χ (fun t => (SpectralTest.lowTest T (t:ℂ)).re)
    (SpectralTest.lowTest_real_nonneg T) hi (-T) T T (Real.exp (-1)/(4*T^2))
    (by linarith) (by linarith) (fun _ ht=>abs_le.mpr ht) (by positivity)
    (fun t ht=>SpectralTest.lowTest_lower hT (abs_le.mpr ht))
  apply hh.trans_eq
  field_simp

/-- Actual NEWshort test comparison, with the inverse-character orientation retained. -/
theorem short_comparison (η : ℝ) (hη : 0<η) :
    ∃ C : ℝ,0<C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (T Δ : ℝ),1≤T →1≤Δ →
      Integrable (fun t : ℝ => (AdmissibleShortTest.test T Δ (t:ℂ)).re*naturalSixth χ t) →
      (∫ t in T..T+1,weightedSixth q (χ⁻¹) t) ≤
      C*(q:ℝ)*((q:ℝ)*(T+2))^η*moment χ (fun t => (AdmissibleShortTest.test T Δ (t:ℂ)).re) := by
  obtain ⟨C,hC,h⟩ := weighted_le_moment η hη
  refine ⟨C*Real.cosh 1,by positivity,?_⟩
  intro q inst χ T Δ hT hΔ hi
  have hh := h q χ (fun t => (AdmissibleShortTest.test T Δ (t:ℂ)).re)
    (fun t=>(AdmissibleShortTest.real_pos T Δ t).le) hi T (T+1) (T+1) (1/Real.cosh 1)
    (by linarith) (by linarith) (fun t ht=>by rw [abs_of_nonneg (by linarith [ht.1])];exact ht.2)
    (by positivity) (fun t ht=>AdmissibleShortTest.lower hΔ (by linarith) ht)
  apply hh.trans_eq
  rw [show 1+(T+1)=T+2 by ring]
  field_simp

end DirichletWeylBound.NaturalMomentComparison
