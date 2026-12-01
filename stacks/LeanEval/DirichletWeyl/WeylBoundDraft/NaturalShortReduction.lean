module

public import LeanEval.DirichletWeyl.WeylBoundDraft.NaturalTraceBound
public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticNaturalTraceMoment

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.NaturalShortReduction
open Complex MeasureTheory NaturalMomentComparison

/-- The true NEWshort remainder in the quadratic or nonquadratic decomposition. -/
def residual {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T Δ : ℝ)
    (hΔ : 1≤Δ) (hT : Δ^2≤T) : ℂ := by
  classical
  exact if hχ : χ^2=1 then ∑'p,QuadraticWeightedShortPositiveTrace.residual T Δ hΔ hT χ hχ p
  else ∑'p,InfiniteWeightedShortAFEConvergence.residual T Δ hΔ hT χ hχ p

/-- Both genuine traces bound the full natural moment from geometry minus the signed remainder. -/
theorem tested_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) (hp : χ.IsPrimitive) (hne : χ≠1)
    (B : OriginalCubicSpectralBasis.Basis χ) (hs : ∀ k,0≤(B.central k).re)
    (A : ℝ) (hA : 0≤A)
    (hg : ((∑'p,InfiniteWeightedShortAFEConvergence.geometry T Δ χ p)-residual χ T Δ hΔ hT).re≤A) :
    Integrable (fun t : ℝ => (AdmissibleShortTest.test T Δ (t:ℂ)).re*FrickeOrientedMoment.naturalSixth χ t) ∧
    moment χ (fun t => (AdmissibleShortTest.test T Δ (t:ℂ)).re)≤(4*Real.pi)*A := by
  have hc:=NaturalTraceBound.short_cusp_nonneg χ T Δ hΔ hT B hp hs
  by_cases hχ : χ^2=1
  · refine ⟨QuadraticNaturalTraceMoment.short_integrable χ T Δ hΔ hT hp hχ hne,?_⟩
    have hid:=QuadraticNaturalTraceMoment.short_identity χ T Δ hΔ hT B hp hχ hne
    simp only [residual,dite_eq_left hχ,Complex.sub_re] at hg
    have h : (4*Real.pi)⁻¹*moment χ (fun t => (AdmissibleShortTest.test T Δ (t:ℂ)).re)≤A := by linarith
    calc
      _=(4*Real.pi)*((4*Real.pi)⁻¹*moment χ (fun t => (AdmissibleShortTest.test T Δ (t:ℂ)).re)) := by field_simp
      _≤_ := mul_le_mul_of_nonneg_left h (by positivity)
  · refine ⟨NaturalTraceMoment.short_integrable χ T Δ hΔ hT hp hχ,?_⟩
    have hid:=NaturalTraceMoment.short_identity χ T Δ hΔ hT B hp hχ
    simp only [residual,dite_eq_right hχ,Complex.sub_re] at hg
    have h : (2*Real.pi)⁻¹*moment χ (fun t => (AdmissibleShortTest.test T Δ (t:ℂ)).re)≤A := by linarith
    calc
      _=(2*Real.pi)*((2*Real.pi)⁻¹*moment χ (fun t => (AdmissibleShortTest.test T Δ (t:ℂ)).re)) := by field_simp
      _≤(2*Real.pi)*A := mul_le_mul_of_nonneg_left h (by positivity)
      _≤_ := by nlinarith [Real.pi_pos]

end DirichletWeylBound.NaturalShortReduction
