module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BesselJ

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.BesselI

open Complex MeasureTheory Set Filter Metric
open scoped Topology

/-- Actual modified-I Poisson integrand and all its argument derivatives. -/
noncomputable def angularJet (k : ℕ) (ν : ℂ) (x u : ℝ) : ℂ :=
  (u : ℂ)^k * Complex.exp ((x : ℂ)*(u : ℂ)) * BesselJ.weight ν u

noncomputable def angularIntegral (k : ℕ) (ν : ℂ) (x : ℝ) : ℂ :=
  ∫ u in Ioo (-1 : ℝ) 1, angularJet k ν x u

/-- Classical Poisson normalization of the modified first-kind Bessel function. -/
noncomputable def besseli (ν : ℂ) (x : ℝ) : ℂ :=
  BesselJ.normalization ν x * angularIntegral 0 ν x

lemma integrable_angularJet (k : ℕ) {ν : ℂ} (hν : -(1/2 : ℝ) < ν.re) (x : ℝ) :
    IntegrableOn (angularJet k ν x) (Ioo (-1) 1) := by
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp
    ((BesselJ.intervalIntegrable_weight hν).continuousOn_mul
      (show ContinuousOn (fun u : ℝ => (u : ℂ)^k*Complex.exp ((x : ℂ)*(u : ℂ)))
        (uIcc (-1) 1) from (by fun_prop : Continuous _).continuousOn))

lemma norm_angularJet_le (k : ℕ) (ν : ℂ) (x : ℝ) {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    ‖angularJet k ν x u‖ ≤ Real.exp |x| * ‖BesselJ.weight ν u‖ := by
  have hu' : |u| ≤ 1 := abs_le.mpr ⟨hu.1.le,hu.2.le⟩
  have hp : |u|^k ≤ 1 := pow_le_one₀ (abs_nonneg _) hu'
  rw [angularJet,norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,Complex.norm_exp]
  simp only [mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have hxu : x*u ≤ |x| := (le_abs_self (x*u)).trans (by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hu')
  simpa only [one_mul] using mul_le_mul hp (Real.exp_le_exp.mpr hxu)
    (Real.exp_pos _).le (by norm_num : (0 : ℝ) ≤ 1)

lemma hasDerivAt_angularJet (k : ℕ) (ν : ℂ) (x u : ℝ) :
    HasDerivAt (fun x : ℝ => angularJet k ν x u) (angularJet (k+1) ν x u) x := by
  have h := (((hasDerivAt_id x).ofReal_comp.mul_const (u : ℂ)).cexp.const_mul
    ((u : ℂ)^k)).mul_const (BesselJ.weight ν u)
  refine h.congr_deriv ?_
  simp only [angularJet,pow_succ,id_eq,Complex.ofReal_one,one_mul]
  ring

lemma hasDerivAt_angularIntegral (k : ℕ) {ν : ℂ} (hν : -(1/2 : ℝ) < ν.re) (x : ℝ) :
    HasDerivAt (angularIntegral k ν) (angularIntegral (k+1) ν x) x := by
  have hb : ∀ᵐ u ∂volume.restrict (Ioo (-1 : ℝ) 1), ∀ y ∈ ball x 1,
      ‖angularJet (k+1) ν y u‖ ≤ Real.exp (|x|+1)*‖BesselJ.weight ν u‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    intro y hy
    have hd : |y-x| < 1 := by simpa only [mem_ball,Real.dist_eq] using hy
    have hh : |y| ≤ |x|+1 := by simpa only [Real.norm_eq_abs] using
      (norm_le_norm_sub_add y x).trans (by simpa only [Real.norm_eq_abs] using
        (show |y-x|+|x| ≤ |x|+1 by linarith))
    exact (norm_angularJet_le (k+1) ν y hu).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hh) (norm_nonneg _))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds x (by norm_num))
    (Eventually.of_forall fun y => (integrable_angularJet k hν y).aestronglyMeasurable)
    (integrable_angularJet k hν x) (integrable_angularJet (k+1) hν x).aestronglyMeasurable
    hb ((BesselJ.integrable_weight hν).norm.const_mul _)
    (Eventually.of_forall fun u y _ => hasDerivAt_angularJet k ν y u)).2

lemma continuous_angularIntegral (k : ℕ) {ν : ℂ} (hν : -(1/2 : ℝ) < ν.re) :
    Continuous (angularIntegral k ν) := continuous_iff_continuousAt.mpr fun x =>
  (hasDerivAt_angularIntegral k hν x).continuousAt

lemma hasDerivAt_besseli {ν : ℂ} (hν : -(1/2 : ℝ) < ν.re) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (besseli ν)
      (ν/(x : ℂ)*besseli ν x+BesselJ.normalization ν x*angularIntegral 1 ν x) x := by
  refine ((BesselJ.hasDerivAt_normalization ν hx).mul (hasDerivAt_angularIntegral 0 hν x)).congr_deriv ?_
  simp only [besseli]
  ring

lemma angularJet_order_add_one (k : ℕ) (ν : ℂ) (x : ℝ) {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    angularJet k (ν+1) x u = angularJet k ν x u-angularJet (k+2) ν x u := by
  have hn := Complex.ofReal_ne_zero.mpr (BesselJ.one_sub_sq_pos hu).ne'
  simp only [angularJet,BesselJ.weight]
  rw [show ν+1-1/2=(ν-1/2)+1 by ring,Complex.cpow_add _ _ hn,Complex.cpow_one]
  push_cast
  rw [pow_add]
  ring

lemma angularIntegral_order_add_one (k : ℕ) {ν : ℂ} (hν : -(1/2 : ℝ) < ν.re) (x : ℝ) :
    angularIntegral k (ν+1) x = angularIntegral k ν x-angularIntegral (k+2) ν x := by
  unfold angularIntegral
  rw [← integral_sub (integrable_angularJet k hν x) (integrable_angularJet (k+2) hν x)]
  exact setIntegral_congr_fun measurableSet_Ioo (fun u hu => angularJet_order_add_one k ν x hu)

lemma continuousOn_raised_angularJet {ν : ℂ} (hν : -(1/2 : ℝ) < ν.re) (x : ℝ) :
    ContinuousOn (angularJet 0 (ν+1) x) (Icc (-1) 1) := by
  have he : angularJet 0 (ν+1) x = fun u : ℝ => Complex.exp ((x : ℂ)*(u : ℂ))*BesselJ.integrand (ν+1) 0 u := by
    funext u; simp [angularJet,BesselJ.integrand]
  rw [he]
  exact (by fun_prop : Continuous _).continuousOn.mul (BesselJ.continuousOn_raised_integrand hν 0)

lemma hasDerivAt_raised_angularJet {ν : ℂ} (hν : -(1/2 : ℝ) < ν.re)
    (x : ℝ) {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (angularJet 0 (ν+1) x)
      ((x : ℂ)*angularJet 0 (ν+1) x u-(2*ν+1)*angularJet 1 ν x u) u := by
  have h := (((hasDerivAt_id u).ofReal_comp.const_mul (x : ℂ)).cexp).mul
    (BesselJ.hasDerivAt_raised_integrand hν 0 hu)
  have hf : angularJet 0 (ν+1) x =
      (fun v : ℝ => Complex.exp ((x : ℂ)*(id v : ℝ)) * BesselJ.integrand (ν+1) 0 v) := by
    funext v; simp [angularJet,BesselJ.integrand]
  rw [hf]
  refine h.congr_deriv ?_
  simp [angularJet,BesselJ.integrand]
  ring

lemma angularIntegral_raising {ν : ℂ} (hν : -(1/2 : ℝ) < ν.re) (x : ℝ) :
    (2*ν+1)*angularIntegral 1 ν x = (x : ℂ)*angularIntegral 0 (ν+1) x := by
  have hp : -(1/2 : ℝ) < (ν+1).re := by simp; linarith
  have hi := ((integrable_angularJet 0 hp x).const_mul (x : ℂ)).sub
    ((integrable_angularJet 1 hν x).const_mul (2*ν+1))
  have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (-1 : ℝ) ≤ 1)
    (continuousOn_raised_angularJet hν x) (fun u hu => hasDerivAt_raised_angularJet hν x hu)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr hi)
  have hend : angularJet 0 (ν+1) x (-1) = 0 ∧ angularJet 0 (ν+1) x 1 = 0 := by
    have hn : ν+1-1/2 ≠ 0 := by intro h; have hh := congrArg Complex.re h; simp at hh; linarith
    norm_num only [angularJet,BesselJ.weight,pow_zero,one_mul,neg_one_sq,one_pow,
      sub_self,Complex.ofReal_zero,Complex.zero_cpow hn,mul_zero,and_self]
  rw [hend.1,hend.2,sub_self,intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    integral_Ioc_eq_integral_Ioo,integral_sub ((integrable_angularJet 0 hp x).const_mul _)
      ((integrable_angularJet 1 hν x).const_mul _),integral_const_mul,integral_const_mul] at hd
  exact (sub_eq_zero.mp hd).symm

lemma normalization_raising {ν : ℂ} (hν : -(1/2 : ℝ) < ν.re) {x : ℝ} (hx : 0 < x) :
    (2*ν+1)*BesselJ.normalization (ν+1) x = (x : ℂ)*BesselJ.normalization ν x := by
  have hn : ν+1/2 ≠ 0 := by intro he; have h := congrArg Complex.re he; simp at h; linarith
  rw [BesselJ.normalization,BesselJ.normalization,
    Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (show x/2 ≠ 0 by positivity)),Complex.cpow_one,
    show ν+1+1/2=(ν+1/2)+1 by ring,Complex.Gamma_add_one _ hn]
  simp only [div_eq_mul_inv,mul_inv_rev]
  calc
    _ = ((ν+1/2)*(ν+1/2)⁻¹) * ((x : ℂ)*((x/2 : ℝ) : ℂ)^ν *
      (Real.sqrt Real.pi : ℂ)⁻¹ * (Complex.Gamma (ν+1/2))⁻¹) := by push_cast; norm_num only [Complex.ofReal_ofNat]; ring_nf
    _ = _ := by rw [mul_inv_cancel₀ hn]; push_cast; norm_num only [Complex.ofReal_ofNat]; ring_nf

lemma normalization_mul_angularIntegral_one {ν : ℂ} (hν : -(1/2 : ℝ) < ν.re) {x : ℝ} (hx : 0 < x) :
    BesselJ.normalization ν x*angularIntegral 1 ν x = besseli (ν+1) x := by
  have hn : 2*ν+1 ≠ 0 := by intro he; have h := congrArg Complex.re he; simp at h; linarith
  apply mul_left_cancel₀ hn
  dsimp [besseli]
  calc
    _ = BesselJ.normalization ν x*((2*ν+1)*angularIntegral 1 ν x) := by ring
    _ = BesselJ.normalization ν x*((x : ℂ)*angularIntegral 0 (ν+1) x) := by rw [angularIntegral_raising hν x]
    _ = ((x : ℂ)*BesselJ.normalization ν x)*angularIntegral 0 (ν+1) x := by ring
    _ = _ := by rw [← normalization_raising hν hx]; ring

lemma hasDerivAt_besseli_standard {ν : ℂ} (hν : -(1/2 : ℝ) < ν.re) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (besseli ν) (ν/(x : ℂ)*besseli ν x+besseli (ν+1) x) x := by
  simpa only [normalization_mul_angularIntegral_one hν hx] using hasDerivAt_besseli hν hx

lemma hasDerivAt_besseli_raised {ν : ℂ} (hν : -(1/2 : ℝ) < ν.re) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (besseli (ν+1)) (besseli ν x-(ν+1)/(x : ℂ)*besseli (ν+1) x) x := by
  have he : besseli (ν+1) =ᶠ[𝓝 x] fun y => BesselJ.normalization ν y*angularIntegral 1 ν y := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact (normalization_mul_angularIntegral_one hν hy).symm
  have hd := (BesselJ.hasDerivAt_normalization ν hx).mul (hasDerivAt_angularIntegral 1 hν x)
  apply HasDerivAt.congr_of_eventuallyEq _ he
  refine hd.congr_deriv ?_
  symm
  have hraise := angularIntegral_order_add_one 0 hν x
  simp only [zero_add] at hraise
  have hnorm := normalization_raising hν hx
  have hone := normalization_mul_angularIntegral_one hν hx
  have hxC := Complex.ofReal_ne_zero.mpr hx.ne'
  dsimp [besseli] at hone ⊢
  field_simp
  linear_combination -(x : ℂ)*BesselJ.normalization ν x*hraise -
    ν*hone - angularIntegral 0 (ν+1) x*hnorm

lemma besseli_order_recurrence {ν : ℂ} (hν : -(1/2 : ℝ) < ν.re) {x : ℝ} (hx : 0 < x) :
    (x : ℂ)*(besseli ν x-besseli (ν+2) x) = 2*(ν+1)*besseli (ν+1) x := by
  have h := (hasDerivAt_besseli_standard (ν := ν+1) (by simp; linarith) hx).unique
    (hasDerivAt_besseli_raised hν hx)
  rw [show ν+1+1=ν+2 by ring] at h
  have hxC := Complex.ofReal_ne_zero.mpr hx.ne'
  field_simp at h
  linear_combination -h

lemma angularIntegral_zero_beta (ν : ℂ) :
    angularIntegral 0 ν 0 = 2*(4 : ℂ)^(ν-1/2)*Complex.betaIntegral (ν+1/2) (ν+1/2) := by
  let f : ℝ → ℂ := fun u => (u : ℂ)^(ν-1/2)*(1-(u : ℂ))^(ν-1/2)
  have hc := intervalIntegral.integral_comp_div_add (a := -1) (b := 1) f (c := 2) (by norm_num) (1/2)
  norm_num only [neg_div,one_div,neg_add_cancel,add_halves,Complex.real_smul] at hc
  have he : (∫ u in Ioo (-1 : ℝ) 1, BesselJ.weight ν u) =
      (4 : ℂ)^(ν-1/2) * ∫ u in (-1 : ℝ)..1, f (u/2+1/2) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro u hu
    rw [BesselJ.weight_beta ν hu]
    dsimp [f]
    congr 3 <;> push_cast <;> ring
  rw [angularIntegral]
  simp only [angularJet,pow_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul]
  rw [he,hc]
  have hbeta : (∫ u : ℝ in 0..1, f u) = Complex.betaIntegral (ν+1/2) (ν+1/2) := by
    unfold Complex.betaIntegral
    congr 1
    funext u
    dsimp [f]
    rw [show ν+1/2-1=ν-1/2 by ring]
  rw [hbeta]
  norm_num only [Complex.ofReal_ofNat]
  ring

lemma angularIntegral_zero {ν : ℂ} (hν : -(1/2 : ℝ) < ν.re) :
    angularIntegral 0 ν 0 = (Real.sqrt Real.pi : ℂ)*Complex.Gamma (ν+1/2)/Complex.Gamma (ν+1) := by
  have ha : 0 < (ν+1/2).re := by simp; linarith
  have hb : 0 < (ν+1).re := by simp; linarith
  have hc : 0 < (2*(ν+1/2)).re := by simp; linarith
  have ga := Complex.Gamma_ne_zero_of_re_pos ha
  have gb := Complex.Gamma_ne_zero_of_re_pos hb
  have gc := Complex.Gamma_ne_zero_of_re_pos hc
  have hd := Complex.Gamma_mul_Gamma_add_half (ν+1/2)
  rw [show ν+1/2+1/2=ν+1 by ring,show 1-2*(ν+1/2)= -2*ν by ring] at hd
  have hp : 2*(4 : ℂ)^(ν-1/2)*(2 : ℂ)^(-2*ν) = 1 := by
    rw [show (4 : ℂ) = (2 : ℝ)*(2 : ℝ) by norm_num,
      Complex.mul_cpow_ofReal_nonneg (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num only [Complex.ofReal_ofNat]
    rw [mul_assoc 2,← Complex.cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0),
      ← Complex.cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0),
      show ν-1/2+(ν-1/2)+(-2*ν)=(-1 : ℂ) by ring,Complex.cpow_neg_one]
    norm_num
  rw [angularIntegral_zero_beta,Complex.betaIntegral_eq_Gamma_mul_div _ _ ha ha,
    show ν+1/2+(ν+1/2)=2*(ν+1/2) by ring]
  rw [← mul_div_assoc]
  apply (div_eq_div_iff gc gb).mpr
  linear_combination 2*(4 : ℂ)^(ν-1/2)*Complex.Gamma (ν+1/2)*hd +
    (Real.sqrt Real.pi : ℂ)*Complex.Gamma (ν+1/2)*Complex.Gamma (2*(ν+1/2))*hp

noncomputable def regularPart (ν : ℂ) (x : ℝ) : ℂ :=
  angularIntegral 0 ν x/((Real.sqrt Real.pi : ℂ)*Complex.Gamma (ν+1/2))

lemma besseli_eq (ν : ℂ) (x : ℝ) :
    besseli ν x = ((x/2 : ℝ) : ℂ)^ν*regularPart ν x := by
  dsimp [besseli,BesselJ.normalization,regularPart]
  ring

lemma continuous_regularPart {ν : ℂ} (hν : -(1/2 : ℝ) < ν.re) :
    Continuous (regularPart ν) := (continuous_angularIntegral 0 hν).div_const _

lemma regularPart_zero {ν : ℂ} (hν : -(1/2 : ℝ) < ν.re) :
    regularPart ν 0 = (Complex.Gamma (ν+1))⁻¹ := by
  have hg := Complex.Gamma_ne_zero_of_re_pos (show 0 < (ν+1/2).re by simp; linarith)
  have hs := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [regularPart,angularIntegral_zero hν]
  simp only [div_eq_mul_inv,mul_inv_rev]
  calc
    _ = ((Real.sqrt Real.pi : ℂ)*(Real.sqrt Real.pi : ℂ)⁻¹)*
      (Complex.Gamma (ν+1/2)*(Complex.Gamma (ν+1/2))⁻¹)*(Complex.Gamma (ν+1))⁻¹ := by ring_nf
    _ = _ := by rw [mul_inv_cancel₀ hs,mul_inv_cancel₀ hg]; ring

end DirichletWeylBound.BesselI
