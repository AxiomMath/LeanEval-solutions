module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

set_option maxSynthPendingDepth 3

noncomputable section
@[expose] public section
namespace DirichletWeylBound.BesselKAsymptoticScalar
open Filter
open scoped Topology

/-- The removable value of sinh(t)/t at zero. -/
def sinhc (t : ℝ) : ℝ := Function.update (fun u : ℝ => Real.sinh u/u) 0 1 t

lemma sinhc_zero : sinhc 0 = 1 := by simp [sinhc]

lemma continuousAt_sinhc_zero : ContinuousAt sinhc 0 := by
  unfold sinhc
  convert (Real.hasDerivAt_sinh 0).continuousAt_div using 1
  simp

lemma sinh_eq (t : ℝ) : Real.sinh t = t*sinhc t := by
  by_cases ht : t=0
  · simp [ht]
  · simp only [sinhc,Function.update_of_ne ht]
    field_simp

lemma tendsto_div_sqrt (v : ℝ) :
    Tendsto (fun x : ℝ => v/Real.sqrt x) atTop (𝓝 0) := by
  simpa only [div_eq_mul_inv,mul_zero,Function.comp_apply] using
    (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).const_mul v

lemma quadratic_identity (v : ℝ) {x : ℝ} (hx : 0 < x) :
    x*(Real.cosh (v/Real.sqrt x)-1) =
      (v^2/2)*(sinhc (v/(2*Real.sqrt x)))^2 := by
  have hs := Real.sq_sqrt hx.le
  have hn := (Real.sqrt_pos.mpr hx).ne'
  have hc := Real.cosh_two_mul (v/(2*Real.sqrt x))
  have hcs := Real.cosh_sq_sub_sinh_sq (v/(2*Real.sqrt x))
  have he : 2*(v/(2*Real.sqrt x))=v/Real.sqrt x := by ring
  rw [he] at hc
  have hb : Real.cosh (v/Real.sqrt x)-1 = 2*(Real.sinh (v/(2*Real.sqrt x)))^2 := by nlinarith
  rw [hb,sinh_eq]
  field_simp
  rw [hs]
  ring

/-- The exact quadratic limit after the original Gaussian rescaling. -/
theorem tendsto_quadratic (v : ℝ) :
    Tendsto (fun x : ℝ => x*(Real.cosh (v/Real.sqrt x)-1)) atTop (𝓝 (v^2/2)) := by
  have harg : Tendsto (fun x : ℝ => v/(2*Real.sqrt x)) atTop (𝓝 0) := by
    simpa only [div_mul_eq_div_div] using tendsto_div_sqrt (v/2)
  have h := (continuousAt_sinhc_zero.tendsto.comp harg).pow 2
  rw [sinhc_zero,one_pow] at h
  have hh := h.const_mul (v^2/2)
  simp only [mul_one] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact (quadratic_identity v hx).symm

end DirichletWeylBound.BesselKAsymptoticScalar
