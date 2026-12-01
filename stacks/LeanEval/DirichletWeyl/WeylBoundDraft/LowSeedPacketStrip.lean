module

public import LeanEval.DirichletWeyl.WeylBoundDraft.LowSeedGammaStrip
public import LeanEval.DirichletWeyl.WeylBoundDraft.LowTestPacketCore

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.LowSeedPacketStrip
open Complex Set

/-- Polynomial root control retaining the exact Gamma-half hyperbolic decay. -/
theorem exists_root_bound : ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, |z.im| ≤ 5/4 →
    ‖LowTestHolomorphicRoot.root z‖ ≤
      C * (1+|z.re|)^3 / Real.sqrt (Real.cosh (Real.pi*z.re)) := by
  obtain ⟨C,hC,hb⟩ := LowSeedGammaStrip.exists_relative_bound
  refine ⟨C,hC,?_⟩
  intro z hz
  have hzp : 3/2-z.im ∈ Icc (1/4 : ℝ) (11/4) := by
    constructor <;> linarith [(abs_le.mp hz).1,(abs_le.mp hz).2]
  have hzm : 3/2+z.im ∈ Icc (1/4 : ℝ) (11/4) := by
    constructor <;> linarith [(abs_le.mp hz).1,(abs_le.mp hz).2]
  have hp := hb (3/2-z.im) z.re hzp
  have hm := hb (3/2+z.im) (-z.re) hzm
  simp only [abs_neg] at hm
  rw [BesselJ.norm_Gamma_half_imaginary] at hp hm
  simp only [mul_neg,Real.cosh_neg] at hm
  have he1 : (3:ℂ)/2+I*z=((3/2-z.im : ℝ):ℂ)+I*(z.re:ℂ) := by
    apply Complex.ext <;> simp <;> try ring
  have he2 : (3:ℂ)/2-I*z=((3/2+z.im : ℝ):ℂ)+I*((-z.re : ℝ):ℂ) := by
    apply Complex.ext <;> simp <;> try ring
  have hsq : ‖LowTestHolomorphicRoot.root z‖^2 = ‖LowTestGammaProduct.product z‖ := by
    rw [←norm_pow,LowTestHolomorphicRoot.square]
    exact hz.trans_lt (by norm_num)
  have hbound : ‖LowTestHolomorphicRoot.root z‖^2 ≤
      (C*(1+|z.re|)^3/Real.sqrt (Real.cosh (Real.pi*z.re)))^2 := by
    rw [hsq,LowTestGammaProduct.product,norm_div,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos Real.pi_pos,he1,he2]
    calc
      _ ≤ (C*(1+|z.re|)^3*(Real.sqrt Real.pi/Real.sqrt (Real.cosh (Real.pi*z.re))))^2 / Real.pi := by
        rw [pow_two]
        exact div_le_div_of_nonneg_right (mul_le_mul hp hm (norm_nonneg _) (by positivity)) Real.pi_pos.le
      _ = _ := by
        rw [mul_pow,mul_pow,div_pow,Real.sq_sqrt Real.pi_pos.le]
        field_simp
  nlinarith [norm_nonneg (LowTestHolomorphicRoot.root z),
    show 0 ≤ C*(1+|z.re|)^3/Real.sqrt (Real.cosh (Real.pi*z.re)) by positivity]

/-- A shifted Gaussian contributes only a fixed constant when `T ≥ 1`. -/
theorem exists_packet_bound : ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T →
    ∀ z : ℂ, |z.im| ≤ 5/4 →
    ‖LowTestSquareRootPacket.packet T z‖ ≤
      C/T * (1+|z.re|)^3 * Real.exp (-z.re^2/(2*T^2)) /
        Real.sqrt (Real.cosh (Real.pi*z.re)) := by
  obtain ⟨C,hC,hb⟩ := exists_root_bound
  refine ⟨Real.exp (25/32)*C,by positivity,?_⟩
  intro T hT z hz
  have hTp : 0<T := lt_of_lt_of_le zero_lt_one hT
  have hsq : z.im^2 ≤ 25/16 := by
    have := (abs_le.mp hz)
    nlinarith [sq_abs z.im]
  have hden : 2 ≤ 2*T^2 := by nlinarith
  have he : Real.exp ((z.im^2-z.re^2)/(2*T^2)) ≤
      Real.exp (25/32)*Real.exp (-z.re^2/(2*T^2)) := by
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [sub_div]
    have h : z.im^2/(2*T^2) ≤ 25/32 := by
      apply (div_le_iff₀ (by positivity : 0<2*T^2)).mpr
      nlinarith
    simpa only [sub_eq_add_neg, neg_div, add_comm] using add_le_add_right h (-(z.re^2/(2*T^2)))
  rw [LowTestSquareRootPacket.norm_packet,abs_of_pos hTp]
  calc
    _ ≤ ((Real.exp (25/32)*Real.exp (-z.re^2/(2*T^2))) *
        (C*(1+|z.re|)^3/Real.sqrt (Real.cosh (Real.pi*z.re))))/T := by
      exact div_le_div_of_nonneg_right (mul_le_mul he (hb z hz) (norm_nonneg _) (by positivity)) hTp.le
    _ = _ := by ring

end DirichletWeylBound.LowSeedPacketStrip
