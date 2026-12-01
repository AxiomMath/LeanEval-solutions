module

public import LeanEval.DirichletWeyl.WeylBoundDraft.HalfLineCutoffLaplace
public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticChannelCutoff
public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticCompactPairHolomorphy
public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticFrickeChannel
public import LeanEval.DirichletWeyl.WeylBoundDraft.CutoffFrickePairing

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.QuadraticFrickePoincareTransform
open Complex MeasureTheory Set Filter PoincareDomainL2 CompactQuotientL2
open QuadraticChannelAdjoint BoundedChannelLaplaceBoundary EisensteinCriticalDomain
open EisensteinCoefficientUniform
open scoped Topology ComplexConjugate FourierTransform
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ^ 2 = 1)
  {n : ℤ} (hn : n ≠ 0) (φ : ℝ → ℂ) (hφ : Continuous φ) {a b : ℝ} (ha : 0 < a)
  (hs : Function.support φ ⊆ Icc a b)
local notation "V" => OriginalFricke.operator χ (value χ n φ hφ ha hs)
local notation "G" => restriction (χ⁻¹) V
local notation "R" => QuadraticChannelCutoff.frickeHeight q a b

include hχ hn in
lemma laplace_eq_convergent {s : ℂ} (hsp : 1 < s.re) :
    laplace G s = FrickeEisensteinPairing.pair χ n φ s := by
  have hupper := QuadraticChannelCutoff.fricke_upper_support_all χ hχ hn φ hφ ha hs
  have hz : 0 < (s - 1/2).re := by simp only [Complex.sub_re]; norm_num; linarith
  have hF : inner ℂ (QuadraticConstantVector.oneVector q) V = 0 := by
    rw [QuadraticPoincareConstant.inner_fricke χ hχ]
    exact QuadraticPoincareConstant.inner_poincare χ hχ hn φ hφ ha hs
  have hl := HalfLineCutoffLaplace.tendsto_integral R G hupper hz
  have he (N : ℕ) := (QuadraticChannelCutoff.inner_logClass (χ⁻¹)
    (QuadraticPoincareConstant.inverse_quadratic χ hχ) V hF N s).symm.trans
      (CutoffFrickePairing.inner_eq_seed_pair χ n φ hφ ha hs N s)
  exact tendsto_nhds_unique (hl.congr' (Eventually.of_forall he))
    (CutoffFrickePairing.tendsto_seed_pair χ n φ hφ ha hs hsp)

include hχ hn in
lemma laplace_eq {s : ℂ} (hsp : 1/2 < s.re) (hs1 : s ≠ 1) :
    laplace G s = FrickeEisensteinPairing.pair χ n φ s := by
  apply eq_of_regularized R G (QuadraticChannelCutoff.fricke_upper_support_all χ hχ hn φ hφ ha hs)
    (FrickeEisensteinPairing.pair χ n φ)
    (QuadraticCompactPairHolomorphy.regularizedPair (χ⁻¹) (fun z => FrickeMatrix.W q • z) n φ)
    (QuadraticCompactPairHolomorphy.analytic_regularizedPair (χ⁻¹) _
      (continuous_const_smul (FrickeMatrix.W q)) n φ hφ ha hs)
    (fun s hs1 => QuadraticCompactPairHolomorphy.regularizedPair_eq (χ⁻¹) _ n φ hs1)
    (fun s hsp => laplace_eq_convergent χ hχ hn φ hφ ha hs hsp) hsp hs1

include hχ hn in
/-- The actual quadratic Fricke transform is the original continued compact pairing almost everywhere. -/
theorem standardTransform_ae_pair :
    QuadraticFrickeChannel.standardTransform χ (value χ n φ hφ ha hs) =ᵐ[volume]
      fun t => conj (FrickeEisensteinPairing.pair χ n φ (criticalPoint t)) := by
  have h := fourier_ae_pair R G (QuadraticChannelCutoff.fricke_upper_support_all χ hχ hn φ hφ ha hs)
    (FrickeEisensteinPairing.pair χ n φ)
    (fun s hsp hs1 => laplace_eq χ hχ hn φ hφ ha hs hsp hs1)
    (fun t ht => (QuadraticCompactPairHolomorphy.analytic_pair_good (χ⁻¹)
      (fun z => FrickeMatrix.W q • z) (continuous_const_smul (FrickeMatrix.W q)) n φ hφ ha hs
      (criticalPoint t) (criticalPoint_mem (χ⁻¹) t (.inl ht))).continuousAt)
  have hr := OriginalChannelStandardDensity.rescale_ae h
  filter_upwards [hr] with t ht
  have he : 2 * Real.pi * (t / (2 * Real.pi)) = t :=
    mul_div_cancel₀ t OriginalChannelStandardDensity.two_pi_pos.ne'
  simpa only [he, QuadraticFrickeChannel.standardTransform, QuadraticFrickeChannel.channelTransform,
    QuadraticChannelAdjoint.channelTransform, ContinuousLinearMap.comp_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
    ScalarFourierResolvent.transform_apply, EisensteinCriticalDomain.criticalPoint] using ht

end DirichletWeylBound.QuadraticFrickePoincareTransform
