module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierParabolicScale
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierCorePointwise
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierScaledCutoff
public import LeanEval.DirichletWeyl.WeylBoundDraft.CoshResidualShapeBounds

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CarrierParabolicCutoff
open Complex Real Set MeasureTheory
open scoped ContDiff

/-- The genuine central cutoff includes the zero residual frequency. -/
def central (ψ : ℝ→ℂ)(R : ℝ)(v : ℝ) : ℂ := ψ v*CarrierDyadicPartition.cutoff (v/R)

def exterior (ψ : ℝ→ℂ)(R : ℝ)(v : ℝ) : ℂ := ψ v*(1-CarrierDyadicPartition.cutoff (v/R))

lemma split (ψ : ℝ→ℂ)(R : ℝ) : ψ=fun v=>central ψ R v+exterior ψ R v := by
  funext v
  unfold central exterior
  ring

lemma smooth {ψ : ℝ→ℂ}(hψ : ContDiff ℝ ∞ ψ)(R : ℝ) : ContDiff ℝ ∞ (central ψ R) :=
  hψ.mul (CarrierScaledCutoff.smooth CarrierDyadicPartition.smooth_cutoff R)

lemma compact {ψ : ℝ→ℂ}(hψ : HasCompactSupport ψ)(R : ℝ) : HasCompactSupport (central ψ R) := hψ.mul_right

lemma supported {ψ : ℝ→ℂ}{R v : ℝ}(hR : 0<R)(hv : v∈Function.support (central ψ R)) :
    v∈Function.support ψ ∧ |v|≤2*R := by
  have hmul := mul_ne_zero_iff.mp hv
  have hc := CarrierCorePointwise.support_cutoff hmul.2
  have h := _root_.abs_le.mpr hc
  rw [abs_div,abs_of_pos hR] at h
  exact ⟨hmul.1,(div_le_iff₀ hR).mp h⟩

lemma mass {ψ : ℝ→ℂ}(hψ : ContDiff ℝ ∞ ψ)(hψc : HasCompactSupport ψ)
    {R L : ℝ}(hR : 0<R)(_hL : 0≤L)(hb : ∀v,‖ψ v‖≤L) :
    (∫v : ℝ,‖central ψ R v‖)≤L*R*(∫v : ℝ,‖CarrierDyadicPartition.cutoff v‖) := by
  have hc : HasCompactSupport CarrierDyadicPartition.cutoff :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc CarrierCorePointwise.support_cutoff
  have hi := (CarrierDyadicPartition.smooth_cutoff.continuous.integrable_of_hasCompactSupport (μ:=volume) hc).norm
  have hs := (integrable_comp_div_iff (fun v : ℝ=>‖CarrierDyadicPartition.cutoff v‖) hR.ne').mpr hi
  have hci := ((smooth hψ R).continuous.integrable_of_hasCompactSupport (μ:=volume) (compact hψc R)).norm
  calc
    _ ≤ ∫v : ℝ,L*‖CarrierDyadicPartition.cutoff (v/R)‖ := integral_mono hci (hs.const_mul L) (fun v=>by
      rw [central,norm_mul]
      exact mul_le_mul_of_nonneg_right (hb v) (norm_nonneg _))
    _ = _ := by rw [integral_const_mul,CarrierScaledCutoff.integral_norm _ hR];ring

/-- Exact central support bounds the residual phase only by 1+U, including the transition. -/
lemma shape {ψ : ℝ→ℂ}(hs : Function.support ψ⊆Icc (-1:ℝ) 1)
    {T X β D x v : ℝ}(hT : 0<T)(hX : 0<X)(hβ : 0≤β)(hD : 0<D)(hx : |x|≤β*X)
    (hv : v∈Function.support (central ψ (D*CarrierParabolicScale.radius T X))) :
    |x| *CoshResidualPhase.shape v≤8*β*D^2*Real.cosh 1^2*(1+T^2/X) := by
  obtain ⟨hψ,hvr⟩ := supported (mul_pos hD (CarrierParabolicScale.positive hT hX)) hv
  have hv1 := _root_.abs_le.mpr (hs hψ)
  have hsq : v^2≤(2*(D*CarrierParabolicScale.radius T X))^2 := by
    have hh := mul_self_le_mul_self (abs_nonneg v) hvr
    nlinarith [sq_abs v]
  have hquad := CarrierParabolicScale.quadratic (T:=T) hX
  calc
    _ ≤ (β*X)*(Real.cosh 1^2*v^2) := mul_le_mul hx (CoshResidualShapeBounds.quadratic hv1).2
      (CoshResidualPhase.shape_nonneg v) (by positivity)
    _ ≤ (β*X)*(Real.cosh 1^2*(2*(D*CarrierParabolicScale.radius T X))^2) := by gcongr
    _ = (4*β*D^2*Real.cosh 1^2)*(X*(CarrierParabolicScale.radius T X)^2) := by ring
    _ ≤ (4*β*D^2*Real.cosh 1^2)*(2*(1+T^2/X)) := mul_le_mul_of_nonneg_left hquad (by positivity)
    _ = _ := by ring

end DirichletWeylBound.CarrierParabolicCutoff
