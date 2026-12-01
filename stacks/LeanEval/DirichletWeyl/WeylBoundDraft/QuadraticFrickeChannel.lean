module

public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticChannelAdjoint
public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticPoincareConstant
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalChannelStandardDensity
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundedChannelLaplaceBoundary

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.QuadraticFrickeChannel
open Complex MeasureTheory CompactQuotientL2 Filter
open scoped Topology
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- The true quadratic selected transform: opposite-character adjoint after the geometric Fricke action. -/
def channelTransform : DomainL2 q →L[ℂ] ScalarFourierResolvent.H :=
  (QuadraticChannelAdjoint.channelTransform (χ⁻¹)).comp (OriginalFricke.operator χ)

def standardTransform (F : DomainL2 q) (t : ℝ) : ℂ := channelTransform χ F (t / (2 * Real.pi))

lemma standard_add (F G : DomainL2 q) :
    standardTransform χ (F+G) =ᵐ[volume]
      fun t => standardTransform χ F t+standardTransform χ G t := by
  have hh := OriginalChannelStandardDensity.rescale_ae (Lp.coeFn_add (channelTransform χ F) (channelTransform χ G))
  filter_upwards [hh] with t ht
  change channelTransform χ (F+G) (t/(2*Real.pi)) = _
  rw [map_add]
  exact ht

lemma standard_smul (a : ℂ) (F : DomainL2 q) :
    standardTransform χ (a • F) =ᵐ[volume]
      fun t => a*standardTransform χ F t := by
  have hh := OriginalChannelStandardDensity.rescale_ae (Lp.coeFn_smul a (channelTransform χ F))
  filter_upwards [hh] with t ht
  change channelTransform χ (a • F) (t/(2*Real.pi)) = _
  rw [map_smul]
  exact ht

lemma standard_sum {κ : Type*} (s : Finset κ) (a : κ → ℂ) (F : κ → DomainL2 q) :
    standardTransform χ (∑ i∈s, a i • F i) =ᵐ[volume]
      fun t => ∑ i∈s, a i*standardTransform χ (F i) t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [OriginalChannelStandardDensity.rescale_ae (Lp.coeFn_zero ℂ 2 volume)] with t ht
    change channelTransform χ (∑i∈(∅ : Finset κ),a i • F i) (t/(2*Real.pi)) = _
    simp only [Finset.sum_empty,map_zero]
    exact ht
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    filter_upwards [standard_add χ (a i • F i) (∑ j∈s,a j • F j),
      standard_smul χ (a i) (F i),ih] with t hadd hsm hsum
    rw [hadd,hsm,hsum]

lemma integrable_norm_sq (F : DomainL2 q) :
    Integrable (fun t => ‖standardTransform χ F t‖ ^ 2) volume :=
  QuadraticChannelAdjoint.integrable_standard_norm_sq (χ⁻¹) (OriginalFricke.operator χ F)

lemma integral_norm_sq_le (hχ : χ ^ 2 = 1) (F : DomainL2 q) :
    (∫ t : ℝ, ‖standardTransform χ F t‖ ^ 2) ≤ 4 * Real.pi * ‖F‖ ^ 2 := by
  have h := QuadraticChannelAdjoint.integral_standard_norm_sq_le (χ⁻¹)
    (QuadraticPoincareConstant.inverse_quadratic χ hχ) (OriginalFricke.operator χ F)
  simpa only [standardTransform, channelTransform, QuadraticChannelAdjoint.standardTransform,
    ContinuousLinearMap.comp_apply, show ‖OriginalFricke.operator χ F‖ = ‖F‖ from (OriginalFricke.isometry χ).norm_map F] using h

/-- Strong convergence in the original quotient identifies actual pointwise selected coefficients. -/
lemma transform_limit (u : ℕ → DomainL2 q) (v : DomainL2 q) (hu : Tendsto u atTop (𝓝 v))
    (g : ℕ → ℝ → ℂ) (f : ℝ → ℂ)
    (hg : ∀ k, standardTransform χ (u k) =ᵐ[volume] g k)
    (hf : ∀ t, Tendsto (fun k => g k t) atTop (𝓝 (f t))) :
    standardTransform χ v =ᵐ[volume] f := by
  have ht := (channelTransform χ).continuous.continuousAt.tendsto.comp hu
  obtain ⟨ns, hns, hseq⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  have hseq' := (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ)
    (inv_ne_zero OriginalChannelStandardDensity.two_pi_pos.ne')).ae hseq
  filter_upwards [hseq', ae_all_iff.mpr hg] with t ht hal
  have htt : Tendsto (fun k => standardTransform χ (u (ns k)) t) atTop
      (𝓝 (standardTransform χ v t)) := by
    simpa only [standardTransform, Function.comp_apply, smul_eq_mul, div_eq_mul_inv, mul_comm] using ht
  apply tendsto_nhds_unique htt
  exact ((hf t).comp hns.tendsto_atTop).congr' (Eventually.of_forall fun k => (hal (ns k)).symm)

end DirichletWeylBound.QuadraticFrickeChannel
