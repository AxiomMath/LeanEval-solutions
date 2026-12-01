module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierCorePointwise
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierScaledCutoff
public import Mathlib.Analysis.Calculus.Deriv.CompMul
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.CarrierCoreVariation
open CarrierDyadicPartition CarrierCorePartition

lemma norm_deriv_scaled (f : ℝ → ℂ) {R : ℝ} (hR : 0<R) (v : ℝ) :
    ‖deriv (fun v => f (v/R)) v‖=R⁻¹*‖deriv f (v/R)‖ := by
  have he : (fun v => f (v/R))=(fun v => f (R⁻¹*v)) := by funext v;congr 1;ring
  rw [he,deriv_comp_mul_left,norm_smul,Real.norm_of_nonneg (by positivity)]
  rw [show R⁻¹*v=v/R by ring]

/-- The true L1 derivative mass is unchanged under every positive physical rescaling. -/
lemma variation_scaled (f : ℝ → ℂ) {R : ℝ} (hR : 0<R) :
    (∫v : ℝ,‖deriv (fun v => f (v/R)) v‖)=(∫v : ℝ,‖deriv f v‖) := by
  simp_rw [norm_deriv_scaled f hR]
  rw [integral_const_mul,CarrierScaledCutoff.integral_norm (deriv f) hR,←mul_assoc,inv_mul_cancel₀ hR.ne',one_mul]

lemma variation_core {d D R : ℝ} (hd : 0<d) (hD : 0<D) (hR : 0<R) :
    Integrable (fun v : ℝ => ‖deriv (fun v => core d D (v/R)) v‖) ∧
    (∫v : ℝ,‖deriv (fun v => core d D (v/R)) v‖)≤2*(∫v : ℝ,‖deriv cutoff v‖) := by
  have hc : HasCompactSupport cutoff := HasCompactSupport.of_support_subset_isCompact isCompact_Icc CarrierCorePointwise.support_cutoff
  have hi : Integrable (fun v : ℝ => ‖deriv cutoff v‖) :=
    ((smooth_cutoff.continuous_deriv (by simp)).integrable_of_hasCompactSupport hc.deriv).norm
  have hscaled (S : ℝ) (hS : 0<S) : Integrable (fun v : ℝ => ‖deriv (fun v => cutoff (v/S)) v‖) := by
    simp_rw [norm_deriv_scaled cutoff hS]
    exact ((integrable_comp_div_iff _ hS.ne').mpr hi).const_mul _
  have hf : ContDiff ℝ ∞ (fun v : ℝ => cutoff (v/(D*R))) := smooth_cutoff.comp (by fun_prop)
  have hg : ContDiff ℝ ∞ (fun v : ℝ => cutoff (v/(d*R))) := smooth_cutoff.comp (by fun_prop)
  have he : (fun v => core d D (v/R))=(fun v => cutoff (v/(D*R))-cutoff (v/(d*R))) := by
    funext v
    unfold core
    rw [div_div,div_div,mul_comm R D,mul_comm R d]
  have hp (v : ℝ) : ‖deriv (fun v => core d D (v/R)) v‖≤
      ‖deriv (fun v => cutoff (v/(D*R))) v‖+‖deriv (fun v => cutoff (v/(d*R))) v‖ := by
    rw [he]
    have hh := deriv_sub (hf.differentiable (by simp) v) (hg.differentiable (by simp) v)
    change deriv (fun v => cutoff (v/(D*R))-cutoff (v/(d*R))) v=_ at hh
    rw [hh]
    exact norm_sub_le _ _
  have hsum := (hscaled (D*R) (by positivity)).add (hscaled (d*R) (by positivity))
  have hm : AEStronglyMeasurable (fun v : ℝ => ‖deriv (fun v => core d D (v/R)) v‖) :=
    (((smooth_core d D).comp (show ContDiff ℝ ∞ (fun v : ℝ => v/R) by fun_prop)).continuous_deriv (by simp)).norm.aestronglyMeasurable
  have hi' := hsum.mono' hm (Filter.Eventually.of_forall (fun v => by simpa only [norm_norm,Pi.add_apply] using hp v))
  refine ⟨hi',?_⟩
  calc
    _ ≤ ∫v : ℝ,‖deriv (fun v => cutoff (v/(D*R))) v‖+‖deriv (fun v => cutoff (v/(d*R))) v‖ := integral_mono hi' hsum hp
    _ = _ := by
      rw [integral_add (hscaled (D*R) (by positivity)) (hscaled (d*R) (by positivity)),
        variation_scaled cutoff (by positivity : 0<D*R),variation_scaled cutoff (by positivity : 0<d*R)]
      ring

lemma norm_physical_core {ψ : ℝ → ℂ} {L : ℝ} (hL : 0≤L) (hψb : ∀v,‖ψ v‖≤L)
    (d D R v : ℝ) : ‖ψ v*core d D (v/R)‖≤2*L := by
  rw [norm_mul]
  exact (mul_le_mul (hψb v) (norm_core d D (v/R)) (norm_nonneg _) hL).trans_eq (mul_comm _ _)

/-- Uniform genuine total variation of the retained physically localized annular cutoff. -/
lemma variation_physical_core {ψ : ℝ → ℂ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    {L : ℝ} (hL : 0≤L) (hψb : ∀v,‖ψ v‖≤L) {d D R : ℝ} (hd : 0<d) (hD : 0<D) (hR : 0<R) :
    Integrable (fun v : ℝ => ‖deriv (fun v => ψ v*core d D (v/R)) v‖) ∧
    (∫v : ℝ,‖deriv (fun v => ψ v*core d D (v/R)) v‖)≤
      2*(∫v : ℝ,‖deriv ψ v‖)+2*L*(∫v : ℝ,‖deriv cutoff v‖) := by
  have hcore := (smooth_core d D).comp (show ContDiff ℝ ∞ (fun v : ℝ => v/R) by fun_prop)
  have hiψ : Integrable (fun v : ℝ => ‖deriv ψ v‖) := ((hψ.continuous_deriv (by simp)).integrable_of_hasCompactSupport hψc.deriv).norm
  obtain ⟨hicore,hvcore⟩ := variation_core hd hD hR
  have hprod := hψ.mul hcore
  have hi : Integrable (fun v : ℝ => ‖deriv (fun v => ψ v*core d D (v/R)) v‖) := ((hprod.continuous_deriv (by simp)).integrable_of_hasCompactSupport hψc.mul_right.deriv).norm
  have hp (v : ℝ) : ‖deriv (fun v => ψ v*core d D (v/R)) v‖≤
      2*‖deriv ψ v‖+L*‖deriv (fun v => core d D (v/R)) v‖ := by
    have hh := deriv_mul (hψ.differentiable (by simp) v) (hcore.differentiable (by simp) v)
    change deriv (fun v => ψ v*core d D (v/R)) v=
      deriv ψ v*core d D (v/R)+ψ v*deriv (fun v => core d D (v/R)) v at hh
    rw [hh]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul]
    have h₁ := mul_le_mul_of_nonneg_left (norm_core d D (v/R)) (norm_nonneg (deriv ψ v))
    have h₂ := mul_le_mul_of_nonneg_right (hψb v) (norm_nonneg (deriv (fun v => core d D (v/R)) v))
    nlinarith
  refine ⟨hi,?_⟩
  calc
    _ ≤ ∫v : ℝ,2*‖deriv ψ v‖+L*‖deriv (fun v => core d D (v/R)) v‖ :=
      integral_mono hi ((hiψ.const_mul 2).add (hicore.const_mul L)) hp
    _ = 2*(∫v : ℝ,‖deriv ψ v‖)+L*(∫v : ℝ,‖deriv (fun v => core d D (v/R)) v‖) := by
      rw [integral_add (hiψ.const_mul 2) (hicore.const_mul L),integral_const_mul,integral_const_mul]
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hvcore hL]

end DirichletWeylBound.CarrierCoreVariation
