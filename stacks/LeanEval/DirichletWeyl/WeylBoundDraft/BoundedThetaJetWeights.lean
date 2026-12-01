module
public import LeanEval.DirichletWeyl.WeylBoundDraft.PlaneJetSeries
import all LeanEval.DirichletWeyl.WeylBoundDraft.PlaneJetSeries
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactSmoothSeries

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.BoundedThetaJetWeights
open Complex EisensteinSpatialKernel
open scoped ContDiff
variable {ι : Type*}

/-- Multiplying each summand by a fixed complex coefficient preserves its true mixed jets. -/
lemma mixed (c : ι → ℂ) (f : ι → ℕ → ℕ → Plane → ℂ)
    (hf : PlaneJetSeries.HasMixedDerivatives f) :
    PlaneJetSeries.HasMixedDerivatives (fun i j k p => c i * f i j k p) := by
  intro i j k p hp
  have h := (hf i j k p hp).const_mul (c i)
  refine h.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun a => ?_
  simp only [gradient_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

/-- Summable band domination is stable under pointwise domination of each actual jet. -/
lemma band_mono (f g : ι → ℕ → ℕ → Plane → ℂ)
    (hg : PlaneJetSeries.HasSummableBandBounds g)
    (hfg : ∀i j k p, ‖f i j k p‖ ≤ ‖g i j k p‖) :
    PlaneJetSeries.HasSummableBandBounds f := by
  intro j k δ M hδ
  obtain ⟨b,hb,h⟩ := hg j k δ M hδ
  exact ⟨b,hb,fun i p hp => (hfg i j k p).trans (h i p hp)⟩

/-- Every uniformly bounded finite coefficient preserves genuine summable jet envelopes. -/
lemma band (c : ι → ℂ) (hc : ∀i, ‖c i‖ ≤ 1) (f : ι → ℕ → ℕ → Plane → ℂ)
    (hf : PlaneJetSeries.HasSummableBandBounds f) :
    PlaneJetSeries.HasSummableBandBounds (fun i j k p => c i * f i j k p) := by
  apply band_mono _ f hf
  intro i j k p
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hc i)

/-- Bounded finite coefficients preserve all compact derivative envelopes, with explicit scale. -/
lemma compact_derivatives (c : ι → ℂ) (B : ℝ) (hB : 0 ≤ B) (hc : ∀i, ‖c i‖ ≤ B)
    (f : ι → Plane → ℂ) (hs : ∀i, ContDiff ℝ ∞ (f i)) (n : ℕ)
    (hf : CompactSmoothSeries.HasCompactBounds (fun i => iteratedFDeriv ℝ n (f i))) :
    CompactSmoothSeries.HasCompactBounds (fun i => iteratedFDeriv ℝ n (fun p => c i * f i p)) := by
  intro K hK
  obtain ⟨b,hb,h⟩ := hf K hK
  refine ⟨fun i => B*b i,hb.mul_left B,?_⟩
  intro i p hp
  change ‖iteratedFDeriv ℝ n (fun p => c i • f i p) p‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' (a:=c i)
    ((hs i).contDiffAt.of_le (by simp)),norm_smul]
  exact mul_le_mul (hc i) (h i p hp) (norm_nonneg _) hB

end DirichletWeylBound.BoundedThetaJetWeights
