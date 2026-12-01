module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

set_option maxSynthPendingDepth 3

/-!
# The Beta integral over `(0, ∞)`

`∫₀^∞ s^{a-1} (1+s)^{-(a+b)} ds = Γ(a)Γ(b)/Γ(a+b)`, by the substitution `s = x/(1-x)` from Mathlib's `betaIntegral`.
-/

@[expose] public section

open MeasureTheory Set Complex

namespace DirichletWeylBound.POS.Unit.Xi

lemma beta_Ioi_aux {a b : ℂ} (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    ((x / (1 - x) : ℝ) : ℂ) ^ (a - 1) * (1 + ((x / (1 - x) : ℝ) : ℂ)) ^ (-(a + b)) *
        ((|1 / (1 - x) ^ 2| : ℝ) : ℂ) =
      (x : ℂ) ^ (a - 1) * (1 - (x : ℂ)) ^ (b - 1) := by
  obtain ⟨h0, h1⟩ := hx
  have h1x : 0 < 1 - x := by linarith
  set w : ℝ := 1 - x with hw
  have hwC : (w : ℂ) ≠ 0 := by exact_mod_cast h1x.ne'
  have hwc : (1 - (x : ℂ)) = (w : ℂ) := by simp [hw]
  have hdiv : x / w = x * w⁻¹ := div_eq_mul_inv _ _
  have hone : (1 + ((x / w : ℝ) : ℂ)) = ((w⁻¹ : ℝ) : ℂ) := by
    rw [hdiv]; push_cast; field_simp; simp [hw]
  have hwinv : ∀ z : ℂ, ((w⁻¹ : ℝ) : ℂ) ^ z = (w : ℂ) ^ (-z) := by
    intro z
    rw [Complex.ofReal_inv, Complex.inv_cpow_eq_ite]
    rw [if_neg (by simp [Complex.arg_ofReal_of_nonneg h1x.le, Real.pi_pos.ne])]
    rw [Complex.cpow_neg]
  have e1 : ((x / w : ℝ) : ℂ) ^ (a - 1) = (x : ℂ) ^ (a - 1) * (w : ℂ) ^ (-(a - 1)) := by
    rw [hdiv, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg h0.le (inv_nonneg.2 h1x.le), hwinv]
  have e3 : ((|1 / w ^ 2| : ℝ) : ℂ) = (w : ℂ) ^ (-2 : ℂ) := by
    rw [abs_of_pos (by positivity)]
    have : (-2 : ℂ) = ((-2 : ℤ) : ℂ) := by norm_num
    rw [this, Complex.cpow_intCast]
    push_cast; simp [zpow_neg]
  rw [e1, hone, hwinv, e3, hwc]
  have : (w : ℂ) ^ (-(a - 1)) * (w : ℂ) ^ (-(-(a + b))) * (w : ℂ) ^ (-2 : ℂ) = (w : ℂ) ^ (b - 1) := by
    rw [← Complex.cpow_add _ _ hwC, ← Complex.cpow_add _ _ hwC]
    congr 1; ring
  calc (x : ℂ) ^ (a - 1) * (w : ℂ) ^ (-(a - 1)) * (w : ℂ) ^ (-(-(a + b))) * (w : ℂ) ^ (-2 : ℂ)
      = (x : ℂ) ^ (a - 1) * ((w : ℂ) ^ (-(a - 1)) * (w : ℂ) ^ (-(-(a + b))) * (w : ℂ) ^ (-2 : ℂ)) := by ring
    _ = _ := by rw [this]

lemma beta_Ioi_image : (fun x : ℝ => x / (1 - x)) '' Ioo 0 1 = Ioi 0 := by
  ext y
  simp only [mem_image, mem_Ioo, mem_Ioi]
  constructor
  · rintro ⟨x, ⟨h0, h1⟩, rfl⟩
    exact div_pos h0 (by linarith)
  · intro hy
    refine ⟨y / (1 + y), ⟨by positivity, ?_⟩, ?_⟩
    · rw [div_lt_one (by positivity)]; linarith
    · have : 1 - y / (1 + y) = 1 / (1 + y) := by field_simp; ring
      rw [this]; field_simp

lemma beta_Ioi_deriv (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivWithinAt (fun x : ℝ => x / (1 - x)) (1 / (1 - x) ^ 2) (Ioo 0 1) x := by
  have h1x : 1 - x ≠ 0 := by linarith [hx.2]
  have := ((hasDerivAt_id x).div ((hasDerivAt_id x).const_sub 1) h1x)
  refine (this.congr_deriv ?_).hasDerivWithinAt
  simp only [id]; field_simp; ring

lemma beta_Ioi_injOn : (Ioo (0 : ℝ) 1).InjOn (fun x : ℝ => x / (1 - x)) := by
  intro x hx y hy h
  have hx1 : 1 - x ≠ 0 := by linarith [hx.2]
  have hy1 : 1 - y ≠ 0 := by linarith [hy.2]
  simp only at h
  rw [div_eq_div_iff hx1 hy1] at h
  linarith

/-- The Beta integral over `(0,∞)`. -/
theorem beta_Ioi {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    IntegrableOn (fun s : ℝ => (s : ℂ) ^ (a - 1) * (1 + (s : ℂ)) ^ (-(a + b))) (Ioi 0) ∧
      ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ (a - 1) * (1 + (s : ℂ)) ^ (-(a + b)) =
        Complex.Gamma a * Complex.Gamma b / Complex.Gamma (a + b) := by
  have hab : 0 < (a + b).re := by simp; linarith
  have hconv := Complex.betaIntegral_convergent ha hb
  have hI : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (a - 1) * (1 - (x : ℂ)) ^ (b - 1)) (Ioo 0 1) := by
    have h := hconv.def'
    rw [uIoc_of_le zero_le_one] at h
    exact h.mono_set Ioo_subset_Ioc_self
  have hsm := (integrableOn_image_iff_integrableOn_abs_deriv_smul (s := Ioo (0 : ℝ) 1)
    (f := fun x : ℝ => x / (1 - x)) measurableSet_Ioo beta_Ioi_deriv beta_Ioi_injOn
    (fun s : ℝ => (s : ℂ) ^ (a - 1) * (1 + (s : ℂ)) ^ (-(a + b))))
  rw [beta_Ioi_image] at hsm
  have hcongr : EqOn (fun x : ℝ => |1 / (1 - x) ^ 2| • ((fun s : ℝ => (s : ℂ) ^ (a - 1) * (1 + (s : ℂ)) ^ (-(a + b))) (x / (1 - x))))
      (fun x : ℝ => (x : ℂ) ^ (a - 1) * (1 - (x : ℂ)) ^ (b - 1)) (Ioo 0 1) := by
    intro x hx
    simp only [Complex.real_smul]
    rw [← beta_Ioi_aux (a := a) (b := b) x hx]; ring
  refine ⟨hsm.2 ((hI.congr_fun hcongr.symm measurableSet_Ioo)), ?_⟩
  have := integral_image_eq_integral_abs_deriv_smul (s := Ioo (0 : ℝ) 1)
    (f := fun x : ℝ => x / (1 - x)) measurableSet_Ioo beta_Ioi_deriv beta_Ioi_injOn
    (fun s : ℝ => (s : ℂ) ^ (a - 1) * (1 + (s : ℂ)) ^ (-(a + b)))
  rw [beta_Ioi_image] at this
  rw [this, setIntegral_congr_fun measurableSet_Ioo hcongr]
  have hb2 : ∫ x in Ioo (0 : ℝ) 1, (x : ℂ) ^ (a - 1) * (1 - (x : ℂ)) ^ (b - 1) = Complex.betaIntegral a b := by
    unfold Complex.betaIntegral
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  rw [hb2]
  have hG := Complex.Gamma_mul_Gamma_eq_betaIntegral ha hb
  have hne := Complex.Gamma_ne_zero_of_re_pos hab
  field_simp
  rw [hG]; ring

end DirichletWeylBound.POS.Unit.Xi
