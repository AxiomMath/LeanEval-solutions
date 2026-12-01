module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BesselKConnection
public import LeanEval.DirichletWeyl.WeylBoundDraft.BesselI
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.BesselIKConnection

open Complex MeasureTheory Set Filter BesselI
open scoped Topology

lemma eq_of_deriv_zero_of_limit {f : ℝ → ℂ} {L : ℂ}
    (hd : ∀ x : ℝ, 0 < x → HasDerivAt f 0 x) (hl : Tendsto f (𝓝[>] 0) (𝓝 L))
    {x : ℝ} (hx : 0 < x) : f x = L := by
  have hc (y : ℝ) (hy : 0 < y) : f x = f y := isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt)
    (fun y hy => (hd y hy).deriv) hx hy
  have hh : Tendsto f (𝓝[>] 0) (𝓝 (f x)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact hc y hy
  exact tendsto_nhds_unique hh hl

lemma hasDerivAt_K_raised (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (BesselK.K (ν+1)) (-BesselK.K ν x-(ν+1)/(x : ℂ)*BesselK.K (ν+1) x) x := by
  convert BesselK.hasDerivAt_K_x_standard (ν+1) hx using 1
  have h := BesselK.K_order_recurrence (ν+1) hx
  rw [show ν+1-1=ν by ring] at h
  have hxC := Complex.ofReal_ne_zero.mpr hx.ne'
  field_simp
  linear_combination h

/-- x times the mixed K/I Wronskian in adjacent-order form. -/
noncomputable def mixedWronskian (ν : ℂ) (x : ℝ) : ℂ :=
  (x : ℂ)*(BesselK.K ν x*besseli (ν+1) x+BesselK.K (ν+1) x*besseli ν x)

lemma hasDerivAt_mixedWronskian {ν : ℂ} (hν : -(1/2 : ℝ) < ν.re) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (mixedWronskian ν) 0 x := by
  have hd := (hasDerivAt_id x).ofReal_comp.mul
    (((BesselK.hasDerivAt_K_x_standard ν hx).mul (hasDerivAt_besseli_raised hν hx)).add
      ((hasDerivAt_K_raised ν hx).mul (hasDerivAt_besseli_standard hν hx)))
  refine HasDerivAt.congr_deriv (f := mixedWronskian ν) hd ?_
  · symm
    simp only [id_eq,Complex.ofReal_one,Pi.mul_apply,Pi.add_apply]
    have hxC := Complex.ofReal_ne_zero.mpr hx.ne'
    field_simp
    ring

lemma mixedWronskian_raise {ν : ℂ} (hν : -(1/2 : ℝ) < ν.re) {x : ℝ} (hx : 0 < x) :
    mixedWronskian (ν+1) x = mixedWronskian ν x := by
  have hK := BesselK.K_order_recurrence (ν+1) hx
  rw [show ν+1-1=ν by ring,show ν+1+1=ν+2 by ring] at hK
  have hI := besseli_order_recurrence hν hx
  dsimp [mixedWronskian]
  rw [show ν+1+1=ν+2 by ring]
  linear_combination besseli (ν+1) x*hK - BesselK.K (ν+1) x*hI

lemma mixedWronskian_scaled (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    mixedWronskian ν x =
      (x : ℂ)^2/4 * (2*((x/2 : ℝ) : ℂ)^ν*BesselK.K ν x)*regularPart (ν+1) x +
      (2*((x/2 : ℝ) : ℂ)^(ν+1)*BesselK.K (ν+1) x)*regularPart ν x := by
  rw [mixedWronskian,besseli_eq,besseli_eq,
    Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (show x/2 ≠ 0 by positivity)),Complex.cpow_one]
  push_cast
  ring

lemma tendsto_mixedWronskian {ν : ℂ} (hν : 0 < ν.re) :
    Tendsto (mixedWronskian ν) (𝓝[>] 0) (𝓝 1) := by
  have hp : -(1/2 : ℝ) < ν.re := by linarith
  have hp' : -(1/2 : ℝ) < (ν+1).re := by simp; linarith
  have hscale : Tendsto (fun x : ℝ => (x : ℂ)^2/4) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Continuous (fun x : ℝ => (x : ℂ)^2/4) by fun_prop).continuousAt.tendsto.mono_left
      (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have hreg := (continuous_regularPart hp).continuousAt.tendsto.mono_left
    (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have hreg' := (continuous_regularPart hp').continuousAt.tendsto.mono_left
    (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have h := ((hscale.mul (BesselKConnection.tendsto_scaled_K hν)).mul hreg').add
    ((BesselKConnection.tendsto_scaled_K (ν := ν+1) (by simp; linarith)).mul hreg)
  have hg := Complex.Gamma_ne_zero_of_re_pos (show 0 < (ν+1).re by simp; linarith)
  simp only [regularPart_zero hp,zero_mul,zero_add,mul_inv_cancel₀ hg] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (mixedWronskian_scaled ν hx).symm

/-- The normalized mixed Wronskian, derived from the actual integral definitions. -/
theorem mixedWronskian_eq_one {ν : ℂ} (hν : -(1/2 : ℝ) < ν.re) {x : ℝ} (hx : 0 < x) :
    mixedWronskian ν x = 1 := by
  rw [← mixedWronskian_raise hν hx]
  exact eq_of_deriv_zero_of_limit (fun y hy => hasDerivAt_mixedWronskian (by simp; linarith) hy)
    (tendsto_mixedWronskian (by simp; linarith)) hx

/-- x times the I_-nu/I_nu Wronskian. -/
noncomputable def firstWronskian (ν : ℂ) (x : ℝ) : ℂ :=
  2*ν*besseli ν x*besseli (-ν) x + (x : ℂ)*
    (besseli (ν+1) x*besseli (-ν) x-besseli ν x*besseli (-ν+1) x)

lemma hasDerivAt_firstWronskian {ν : ℂ}
    (hν : -(1/2 : ℝ) < ν.re) (hν' : ν.re < 1/2) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (firstWronskian ν) 0 x := by
  have hm : -(1/2 : ℝ) < (-ν).re := by simp; linarith
  have hd := (((hasDerivAt_besseli_standard hν hx).const_mul (2*ν)).mul
    (hasDerivAt_besseli_standard hm hx)).add ((hasDerivAt_id x).ofReal_comp.mul
      (((hasDerivAt_besseli_raised hν hx).mul (hasDerivAt_besseli_standard hm hx)).sub
        ((hasDerivAt_besseli_standard hν hx).mul (hasDerivAt_besseli_raised hm hx))))
  refine HasDerivAt.congr_deriv (f := firstWronskian ν) hd ?_
  · symm
    simp only [id_eq,Complex.ofReal_one,Pi.mul_apply,Pi.sub_apply]
    have hxC := Complex.ofReal_ne_zero.mpr hx.ne'
    field_simp
    ring

lemma firstWronskian_scaled (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    firstWronskian ν x = 2*ν*regularPart ν x*regularPart (-ν) x + (x : ℂ)^2/2*
      (regularPart (ν+1) x*regularPart (-ν) x-regularPart ν x*regularPart (-ν+1) x) := by
  have hxC := Complex.ofReal_ne_zero.mpr (show x/2 ≠ 0 by positivity)
  have hcp : ((x/2 : ℝ) : ℂ)^ν*((x/2 : ℝ) : ℂ)^(-ν) = 1 := by
    rw [← Complex.cpow_add _ _ hxC,add_neg_cancel,Complex.cpow_zero]
  simp only [firstWronskian,besseli_eq]
  rw [Complex.cpow_add _ _ hxC,Complex.cpow_add _ _ hxC,Complex.cpow_one]
  push_cast at hcp ⊢
  linear_combination (2*ν*regularPart ν x*regularPart (-ν) x + (x : ℂ)^2/2*
    (regularPart (ν+1) x*regularPart (-ν) x-regularPart ν x*regularPart (-ν+1) x))*hcp

lemma firstWronskian_eq {ν : ℂ}
    (hν : -(1/2 : ℝ) < ν.re) (hν' : ν.re < 1/2) {x : ℝ} (hx : 0 < x) :
    firstWronskian ν x = 2*ν*(Complex.Gamma (ν+1))⁻¹*(Complex.Gamma (-ν+1))⁻¹ := by
  let f : ℝ → ℂ := fun x => 2*ν*regularPart ν x*regularPart (-ν) x + (x : ℂ)^2/2*
    (regularPart (ν+1) x*regularPart (-ν) x-regularPart ν x*regularPart (-ν+1) x)
  have hm : -(1/2 : ℝ) < (-ν).re := by simp; linarith
  have hp : -(1/2 : ℝ) < (ν+1).re := by simp; linarith
  have hmp : -(1/2 : ℝ) < (-ν+1).re := by simp; linarith
  have hc : Continuous f := by
    dsimp [f]
    exact (((continuous_regularPart hν).const_mul _).mul (continuous_regularPart hm)).add
      ((by fun_prop : Continuous (fun x : ℝ => (x : ℂ)^2/2)).mul
        (((continuous_regularPart hp).mul (continuous_regularPart hm)).sub
          ((continuous_regularPart hν).mul (continuous_regularPart hmp))))
  have hl := hc.continuousAt.tendsto.mono_left
    (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have hf : f 0 = 2*ν*(Complex.Gamma (ν+1))⁻¹*(Complex.Gamma (-ν+1))⁻¹ := by
    simp [f,regularPart_zero hν,regularPart_zero hm]
  rw [hf] at hl
  apply eq_of_deriv_zero_of_limit (fun y hy => hasDerivAt_firstWronskian hν hν' hy) _ hx
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (firstWronskian_scaled ν hy).symm

lemma connection_wronskian {ν : ℂ}
    (hν : -(1/2 : ℝ) < ν.re) (hν' : ν.re < 1/2) {x : ℝ} (hx : 0 < x) :
    BesselK.K ν x*firstWronskian ν x = besseli (-ν) x-besseli ν x := by
  have hm : -(1/2 : ℝ) < (-ν).re := by simp; linarith
  have hp := mixedWronskian_eq_one hν hx
  have hn := mixedWronskian_eq_one hm hx
  have hk := BesselK.K_order_recurrence ν hx
  dsimp [mixedWronskian] at hp hn
  have hKm : BesselK.K (-ν+1) x = BesselK.K (ν-1) x := by
    rw [show -ν+1=-(ν-1) by ring,BesselK.K_neg_order]
  rw [BesselK.K_neg_order,hKm] at hn
  dsimp [firstWronskian]
  linear_combination besseli (-ν) x*hp - besseli ν x*hn - besseli ν x*besseli (-ν) x*hk

lemma firstWronskian_eq_sin {ν : ℂ}
    (hν : -(1/2 : ℝ) < ν.re) (hν' : ν.re < 1/2) {x : ℝ} (hx : 0 < x) :
    firstWronskian ν x = 2*Complex.sin ((Real.pi : ℂ)*ν)/(Real.pi : ℂ) := by
  by_cases hn : ν = 0
  · subst ν
    simp [firstWronskian,mul_comm]
  rw [firstWronskian_eq hν hν' hx,Complex.Gamma_add_one ν hn]
  have hr := Complex.Gamma_mul_Gamma_one_sub ν
  rw [show 1-ν= -ν+1 by ring] at hr
  calc
    _ = 2*(ν*ν⁻¹)*(Complex.Gamma ν*Complex.Gamma (-ν+1))⁻¹ := by rw [mul_inv_rev,mul_inv_rev]; ring
    _ = _ := by rw [mul_inv_cancel₀ hn,hr,inv_div]; ring

/-- The classical K/I connection, including its removable zero-order identity. -/
theorem connection {ν : ℂ}
    (hν : -(1/2 : ℝ) < ν.re) (hν' : ν.re < 1/2) {x : ℝ} (hx : 0 < x) :
    2*Complex.sin ((Real.pi : ℂ)*ν)*BesselK.K ν x =
      (Real.pi : ℂ)*(besseli (-ν) x-besseli ν x) := by
  have h := connection_wronskian hν hν' hx
  rw [firstWronskian_eq_sin hν hν' hx] at h
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp at h
  linear_combination h

/-- No division by t or sinh(pi*t): this identity is valid at t=0 as well. -/
theorem imaginary_connection (t : ℝ) {x : ℝ} (hx : 0 < x) :
    BesselK.K (I*(2*t : ℝ)) x*(Real.sinh (Real.pi*t) : ℂ) =
      (Real.pi : ℂ)/(4*I) *
        ((besseli (-(I*(2*t : ℝ))) x-besseli (I*(2*t : ℝ)) x)/(Real.cosh (Real.pi*t) : ℂ)) := by
  have h := connection (ν := I*(2*t : ℝ)) (by simp) (by simp) hx
  have hs : Complex.sin ((Real.pi : ℂ)*(I*(2*t : ℝ))) =
      2*I*(Real.sinh (Real.pi*t) : ℂ)*(Real.cosh (Real.pi*t) : ℂ) := by
    rw [show (Real.pi : ℂ)*(I*(2*t : ℝ)) = ((2*(Real.pi*t) : ℝ) : ℂ)*I by push_cast; ring,
      Complex.sin_mul_I,← Complex.ofReal_sinh,Real.sinh_two_mul]
    push_cast
    ring
  rw [hs] at h
  have hc := Complex.ofReal_ne_zero.mpr (Real.cosh_pos (Real.pi*t)).ne'
  rw [div_mul_div_comm]
  apply (eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) Complex.I_ne_zero) hc)).mpr
  linear_combination h

end DirichletWeylBound.BesselIKConnection
