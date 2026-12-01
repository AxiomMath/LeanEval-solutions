module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalFrickePoincareLaplace
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalDampedFrickeTransform
public import LeanEval.DirichletWeyl.WeylBoundDraft.DampedFourierLaplace
public import LeanEval.DirichletWeyl.WeylBoundDraft.L2BoundaryIdentification
public import Mathlib.Analysis.SpecificLimits.Basic

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalFrickeEisensteinBoundary
open Complex MeasureTheory Filter Set PoincareDomainL2 OriginalChannelProjection
open EisensteinCriticalDomain FrickeEisensteinPairing OriginalDampedFrickeTransform
open scoped Topology FourierTransform ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2 ≠ 1)
  (n : ℤ) (φ : ℝ → ℂ) (hφ : Continuous φ) {a b : ℝ} (ha : 0<a)
  (hs : Function.support φ ⊆ Icc a b)

/-- Positive damping identifies the genuine L² transform with the actual continued-Eisenstein compact pairing. -/
theorem damped_pair_ae (σ : ℝ) (hσ : 0<σ) :
    ((𝓕 (damped χ hχ n φ hφ ha hs σ hσ.le) : HalfLineL2Damping.H) : ℝ → ℂ) =ᵐ[volume]
      fun t => (Real.exp (-σ*Real.log (1/((q:ℝ)*a))):ℂ)*
        conj (pair χ n φ (criticalPoint (2*Real.pi*t)+(σ:ℂ))) := by
  apply (ordinary_fourier_ae χ hχ n φ hφ ha hs σ hσ).trans
  apply ae_of_all
  intro t
  dsimp only
  rw [DampedFourierLaplace.integral_eq]
  have hsp : 1/2<(criticalPoint (2*Real.pi*t)+(σ:ℂ)).re := by
    simp only [Complex.add_re,criticalPoint_re,Complex.ofReal_re]
    linarith
  rw [← OriginalFrickePoincareLaplace.eq_pair χ hχ n φ hφ ha hs hsp]
  congr 2
  unfold OriginalFrickePoincareLaplace.laplace
  congr 1
  funext r
  congr 3
  unfold criticalPoint
  push_cast
  ring

include hχ hφ ha hs in
/-- The actual compact pairing is the pointwise boundary limit of the positively damped expressions. -/
lemma tendsto_pair (t : ℝ) :
    Tendsto (fun σ : ℝ => (Real.exp (-σ*Real.log (1/((q:ℝ)*a))):ℂ)*
      conj (pair χ n φ (criticalPoint (2*Real.pi*t)+(σ:ℂ)))) (𝓝 0)
      (𝓝 (conj (pair χ n φ (criticalPoint (2*Real.pi*t))))) := by
  have hc := (analytic_pair_good χ hχ n φ hφ ha hs
    (criticalPoint (2*Real.pi*t)) (criticalPoint_mem (χ⁻¹) _
      (Or.inr (FrickeEisensteinContinuation.inverse_nonquadratic χ hχ)))).continuousAt
  have hp : ContinuousAt (fun σ : ℝ => pair χ n φ (criticalPoint (2*Real.pi*t)+(σ:ℂ))) 0 := by
    have hc' : ContinuousAt (pair χ n φ) (criticalPoint (2*Real.pi*t)+((0:ℝ):ℂ)) := by simpa using hc
    have hg : ContinuousAt (fun σ : ℝ => criticalPoint (2*Real.pi*t)+(σ:ℂ)) 0 := by fun_prop
    exact hc'.tendsto.comp hg.tendsto
  have hh : ContinuousAt (fun σ : ℝ => (Real.exp (-σ*Real.log (1/((q:ℝ)*a))):ℂ)*
      conj (pair χ n φ (criticalPoint (2*Real.pi*t)+(σ:ℂ)))) 0 :=
    (show ContinuousAt (fun σ : ℝ => (Real.exp (-σ*Real.log (1/((q:ℝ)*a))):ℂ)) 0 by fun_prop).mul hp.star
  simpa using hh.tendsto

/-- Genuine channel Fourier coefficients equal the actual continued Eisenstein pairing a.e. on the critical line. -/
theorem channelTransform_ae_pair :
    (channelTransform (χ⁻¹) (FrickeEisensteinContinuation.inverse_nonquadratic χ hχ)
      (OriginalFricke.operator χ (value χ n φ hφ ha hs)) : ℝ → ℂ) =ᵐ[volume]
      fun t => conj (pair χ n φ (criticalPoint (2*Real.pi*t))) := by
  let δ : ℕ → ℝ := fun k => 1/((k:ℝ)+1)
  have hδ : ∀ k, 0<δ k := by intro k; dsimp [δ]; positivity
  have hlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  apply L2BoundaryIdentification.ae_eq
    (fun k => 𝓕 (damped χ hχ n φ hφ ha hs (δ k) (hδ k).le))
    (channelTransform (χ⁻¹) (FrickeEisensteinContinuation.inverse_nonquadratic χ hχ)
      (OriginalFricke.operator χ (value χ n φ hφ ha hs)))
    (fun k t => (Real.exp (-δ k*Real.log (1/((q:ℝ)*a))):ℂ)*
      conj (pair χ n φ (criticalPoint (2*Real.pi*t)+(δ k:ℂ)))) _
  · exact boundary χ hχ n φ hφ ha hs δ (fun k => (hδ k).le) hlim
  · exact fun k => damped_pair_ae χ hχ n φ hφ ha hs (δ k) (hδ k)
  · exact fun t => (tendsto_pair χ hχ n φ hφ ha hs t).comp hlim

end DirichletWeylBound.OriginalFrickeEisensteinBoundary
