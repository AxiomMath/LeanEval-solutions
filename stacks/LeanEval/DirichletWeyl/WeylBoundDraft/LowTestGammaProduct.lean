module
public import LeanEval.DirichletWeyl.WeylBoundDraft.GammaImaginaryNorm
public import LeanEval.DirichletWeyl.WeylBoundDraft.GammaProbabilityBounds
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.LowTestGammaProduct
open Complex Set

/-- The nonvanishing Gamma product is holomorphic on this whole horizontal strip. -/
def strip : Set ℂ := {z | |z.im|<(3:ℝ)/2}
def product (z : ℂ) : ℂ := Gamma ((3:ℂ)/2+I*z)*Gamma ((3:ℂ)/2-I*z)/Real.pi

lemma real_mem (t : ℝ) : (t:ℂ)∈strip := by simp [strip]
lemma neg_mem {z : ℂ} (hz : z∈strip) : -z∈strip := by simpa [strip] using hz
lemma isOpen_strip : IsOpen strip := isOpen_lt (Complex.continuous_im.abs) continuous_const
lemma convex_strip : Convex ℝ strip := by
  have h : strip=Complex.im ⁻¹' Ioo (-(3:ℝ)/2) ((3:ℝ)/2) := by
    ext z
    change |z.im|<(3:ℝ)/2 ↔ -(3:ℝ)/2<z.im ∧ z.im<(3:ℝ)/2
    rw [abs_lt]
    norm_num
  rw [h]
  exact (convex_Ioo _ _).linear_preimage Complex.imCLM.toLinearMap
lemma simplyConnected_strip : IsSimplyConnected strip := by
  let := convex_strip.contractibleSpace ⟨0,real_mem 0⟩
  change SimplyConnectedSpace strip
  infer_instance
lemma plus_re_pos {z : ℂ} (hz : z∈strip) : 0<((3:ℂ)/2+I*z).re := by
  change |z.im|<(3:ℝ)/2 at hz
  have h := (abs_lt.mp hz).2
  simp at *
  linarith
lemma minus_re_pos {z : ℂ} (hz : z∈strip) : 0<((3:ℂ)/2-I*z).re := by
  change |z.im|<(3:ℝ)/2 at hz
  have h := (abs_lt.mp hz).1
  simp at *
  linarith
lemma nonpole {w : ℂ} (hw : 0<w.re) (n : ℕ) : w≠-n := by
  intro h
  have he := congrArg Complex.re h
  simp at he
  have := Nat.cast_nonneg (α:=ℝ) n
  linarith
lemma holomorphic : DifferentiableOn ℂ product strip := by
  intro z hz
  exact (((Complex.differentiableAt_Gamma _ (nonpole (plus_re_pos hz))).comp z (by fun_prop)).mul
    ((Complex.differentiableAt_Gamma _ (nonpole (minus_re_pos hz))).comp z (by fun_prop))).div_const _
    |>.differentiableWithinAt
lemma nonzero {z : ℂ} (hz : z∈strip) : product z≠0 :=
  div_ne_zero (mul_ne_zero (Gamma_ne_zero_of_re_pos (plus_re_pos hz))
    (Gamma_ne_zero_of_re_pos (minus_re_pos hz))) (ofReal_ne_zero.mpr Real.pi_ne_zero)
lemma even (z : ℂ) : product (-z)=product z := by
  simp only [product,mul_neg,sub_neg_eq_add,←sub_eq_add_neg]
  rw [mul_comm]

lemma norm_sq_three_half (t : ℝ) :
    ‖Gamma ((3:ℂ)/2+I*t)‖^2=(t^2+1/4)*Real.pi/Real.cosh (Real.pi*t) := by
  have h0 : (1/2:ℂ)+I*t≠0 := by intro h; have := congrArg Complex.re h; simp at this
  rw [show (3:ℂ)/2+I*t=((1/2:ℂ)+I*t)+1 by ring,Gamma_add_one _ h0,norm_mul,mul_pow,
    GammaImaginaryNorm.norm_sq_half]
  have hn : ‖(1/2:ℂ)+I*t‖^2=t^2+1/4 := by rw [Complex.sq_norm]; simp [Complex.normSq_apply]; ring
  rw [hn]
  ring

/-- Exact real-axis normalization, including every reflection and recurrence constant. -/
lemma real_eq (t : ℝ) : product (t:ℂ)=(( (t^2+1/4)/Real.cosh (Real.pi*t) : ℝ):ℂ) := by
  have hc : (3:ℂ)/2-I*t=starRingEnd ℂ ((3:ℂ)/2+I*t) := by
    simp only [map_add,map_div₀,map_mul,map_ofNat,conj_I,conj_ofReal]
    ring
  rw [product,hc,Gamma_conj,Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_sq_three_half]
  push_cast
  field_simp

lemma zero : product 0=1/4 := by simpa using real_eq 0
lemma real_pos (t : ℝ) : 0<(product (t:ℂ)).re := by
  rw [real_eq,ofReal_re]
  exact div_pos (by positivity) (Real.cosh_pos _)

/-- Compact real Gamma control bounds the product on any closed smaller strip. -/
lemma bounded_on_substrip {σ : ℝ} (_hσ : 0≤σ) (hσlt : σ<3/2) :
    ∃B : ℝ,0<B ∧ ∀z : ℂ,|z.im|≤σ→‖product z‖≤B := by
  have hc : ContinuousOn Real.Gamma (Icc (3/2-σ) (3/2+σ)) :=
    Real.differentiableOn_Gamma_Ioi.continuousOn.mono (by intro x hx; change 0<x; linarith [hx.1])
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  let D := max 1 C
  have hD : 0<D := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨D^2/Real.pi,by positivity,?_⟩
  intro z hz
  have hzp : ((3:ℂ)/2+I*z).re∈Icc (3/2-σ) (3/2+σ) := by
    norm_num [add_re,div_ofNat_re,I_mul_re]; constructor <;> linarith [(abs_le.mp hz).1,(abs_le.mp hz).2]
  have hzm : ((3:ℂ)/2-I*z).re∈Icc (3/2-σ) (3/2+σ) := by
    norm_num [sub_re,div_ofNat_re,I_mul_re]; constructor <;> linarith [(abs_le.mp hz).1,(abs_le.mp hz).2]
  have hp : ‖Gamma ((3:ℂ)/2+I*z)‖≤D := (GammaProbabilityBounds.norm_le_real (by linarith [hzp.1])).trans
    ((le_abs_self _).trans ((hC _ hzp).trans (le_max_right _ _)))
  have hm : ‖Gamma ((3:ℂ)/2-I*z)‖≤D := (GammaProbabilityBounds.norm_le_real (by linarith [hzm.1])).trans
    ((le_abs_self _).trans ((hC _ hzm).trans (le_max_right _ _)))
  rw [product,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  exact div_le_div_of_nonneg_right (by nlinarith [mul_le_mul hp hm (norm_nonneg _) hD.le]) Real.pi_pos.le

end DirichletWeylBound.LowTestGammaProduct
