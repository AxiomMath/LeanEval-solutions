module

public import LeanEval.DirichletWeyl.WeylBoundDraft.HalfLineCutoffLaplace
public import LeanEval.DirichletWeyl.WeylBoundDraft.CutoffFrickePairing
public import LeanEval.DirichletWeyl.WeylBoundDraft.FrickeEisensteinPairing
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalFrickePoincareSupport

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalFrickePoincareLaplace
open Complex MeasureTheory Set Filter PoincareDomainL2 OriginalChannelProjection
open EisensteinCoefficientUniform
open scoped Topology ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2 ≠ 1)
  (n : ℤ) (φ : ℝ → ℂ) (hφ : Continuous φ) {a b : ℝ} (ha : 0<a)
  (hs : Function.support φ ⊆ Icc a b)

/-- The genuine Laplace integral of the original logarithmic channel restriction. -/
def laplace (s : ℂ) : ℂ := ∫ r : ℝ, Complex.exp ((s-1/2)*(r:ℂ))*
  conj (restriction (χ⁻¹) (FrickeEisensteinContinuation.inverse_nonquadratic χ hχ)
    (OriginalFricke.operator χ (value χ n φ hφ ha hs)) r)

lemma integrable {s : ℂ} (hsp : 1/2<s.re) :
    Integrable (fun r : ℝ => Complex.exp ((s-1/2)*(r:ℂ))*
      conj (restriction (χ⁻¹) (FrickeEisensteinContinuation.inverse_nonquadratic χ hχ)
    (OriginalFricke.operator χ (value χ n φ hφ ha hs)) r)) volume :=
  HalfLineLaplace.integrable_exponential (Real.log (1/((q:ℝ)*a)))
    (by simpa using sub_pos.mpr hsp) _
    (OriginalFrickePoincareSupport.restriction_upper_support χ n φ hφ ha hs
      (FrickeEisensteinRows.level_ne_one χ hχ) (FrickeEisensteinContinuation.inverse_nonquadratic χ hχ))

lemma analytic_laplace : AnalyticOnNhd ℂ (laplace χ hχ n φ hφ ha hs) spectralDomain := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_spectralDomain
  intro s hsp
  change 1/2<s.re at hsp
  have hz : 0<(s-1/2).re := by simpa using sub_pos.mpr hsp
  exact ((HalfLineLaplace.differentiableAt_exponential (Real.log (1/((q:ℝ)*a)))
    (restriction (χ⁻¹) (FrickeEisensteinContinuation.inverse_nonquadratic χ hχ)
    (OriginalFricke.operator χ (value χ n φ hφ ha hs)))
    (OriginalFrickePoincareSupport.restriction_upper_support χ n φ hφ ha hs
      (FrickeEisensteinRows.level_ne_one χ hχ) (FrickeEisensteinContinuation.inverse_nonquadratic χ hχ)) hz).comp s
    (differentiableAt_id.sub_const (1/2:ℂ))).differentiableWithinAt

/-- On the genuine convergence half-plane, the two independently justified compact-cutoff limits identify the Laplace integral with the actual Eisenstein pairing. -/
theorem eq_pair_convergent {s : ℂ} (hsp : 1<s.re) :
    laplace χ hχ n φ hφ ha hs s = FrickeEisensteinPairing.pair χ n φ s := by
  have hz : 0<(s-1/2).re := by simp only [Complex.sub_re]; norm_num; linarith
  have hl := HalfLineCutoffLaplace.tendsto_integral (Real.log (1/((q:ℝ)*a)))
    (restriction (χ⁻¹) (FrickeEisensteinContinuation.inverse_nonquadratic χ hχ)
    (OriginalFricke.operator χ (value χ n φ hφ ha hs)))
    (OriginalFrickePoincareSupport.restriction_upper_support χ n φ hφ ha hs
      (FrickeEisensteinRows.level_ne_one χ hχ) (FrickeEisensteinContinuation.inverse_nonquadratic χ hχ)) hz
  have he (N : ℕ) := (CutoffLogProfile.inner_logClass (χ⁻¹)
    (FrickeEisensteinContinuation.inverse_nonquadratic χ hχ)
    (OriginalFricke.operator χ (value χ n φ hφ ha hs)) N s).symm.trans
    (CutoffFrickePairing.inner_eq_seed_pair χ n φ hφ ha hs N s)
  have hl' := hl.congr' (Eventually.of_forall he)
  have hp := CutoffFrickePairing.tendsto_seed_pair χ n φ hφ ha hs hsp
  exact tendsto_nhds_unique hl' hp

/-- Holomorphic uniqueness continues the actual pairing to every point strictly right of the critical line. -/
theorem eq_pair {s : ℂ} (hsp : 1/2<s.re) :
    laplace χ hχ n φ hφ ha hs s = FrickeEisensteinPairing.pair χ n φ s := by
  have htwo : (2:ℂ)∈spectralDomain := by norm_num [spectralDomain]
  apply AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (analytic_laplace χ hχ n φ hφ ha hs)
    (FrickeEisensteinPairing.analytic_pair_spectral χ hχ n φ hφ ha hs)
    EisensteinRegularizedContinuation.isPreconnected_spectralDomain htwo ?_ hsp
  refine Filter.eventually_of_mem (U:={u : ℂ | 1<u.re}) ?_ (fun u hu => eq_pair_convergent χ hχ n φ hφ ha hs hu)
  exact (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num : 1<(2:ℂ).re)

end DirichletWeylBound.OriginalFrickePoincareLaplace
