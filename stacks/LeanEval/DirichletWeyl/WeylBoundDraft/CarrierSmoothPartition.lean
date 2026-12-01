module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortSmallCutoff
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierSlopeLocalization
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory Filter
open scoped ContDiff
namespace DirichletWeylBound.CarrierSmoothPartition

/-- Genuine smooth low, annular and high cutoffs; their sum is exactly one. -/
def low (r v : ℝ) : ℂ := ShortSmallCutoff.cutoff (v/r)
def middle (r R v : ℝ) : ℂ := low R v-low r v
def high (R v : ℝ) : ℂ := 1-low R v

lemma smooth_low (r : ℝ) : ContDiff ℝ ∞ (low r) := ShortSmallCutoff.smooth.comp (by fun_prop)
lemma smooth_middle (r R : ℝ) : ContDiff ℝ ∞ (middle r R) := (smooth_low R).sub (smooth_low r)
lemma smooth_high (R : ℝ) : ContDiff ℝ ∞ (high R) := contDiff_const.sub (smooth_low R)
lemma partition (r R v : ℝ) : low r v+middle r R v+high R v=1 := by unfold middle high;ring

lemma low_one {r v : ℝ} (hr : 0<r) (hv : |v|≤r) : low r v=1 := by
  apply ShortSmallCutoff.one
  rw [abs_div,abs_of_pos hr]
  exact (div_le_one hr).mpr hv

lemma low_zero {r v : ℝ} (hr : 0<r) (hv : 2*r≤|v|) : low r v=0 := by
  have h : ShortSmallCutoff.bump (v/r)=0 := ShortSmallCutoff.bump.zero_of_le_dist (by
    simp only [ShortSmallCutoff.bump,Real.dist_eq,sub_zero,abs_div,abs_of_pos hr]
    exact (le_div_iff₀ hr).mpr (by linarith))
  simp only [low,ShortSmallCutoff.cutoff,h,Complex.ofReal_zero]

lemma tsupport_low {r : ℝ} (hr : 0<r) : tsupport (low r) ⊆ {v : ℝ | |v|≤2*r} := by
  apply closure_minimal _ (isClosed_le continuous_abs continuous_const)
  intro v hv
  by_contra hn
  exact hv (low_zero hr (le_of_lt (lt_of_not_ge hn)))

lemma tsupport_high {R : ℝ} (hR : 0<R) : tsupport (high R) ⊆ {v : ℝ | R≤|v|} := by
  apply closure_minimal _ (isClosed_le continuous_const continuous_abs)
  intro v hv
  by_contra hn
  have hz := low_one hR (le_of_lt (lt_of_not_ge hn))
  exact hv (by simp only [high,hz,sub_self])

lemma tsupport_middle {r R : ℝ} (hr : 0<r) (hrR : r≤R) :
    tsupport (middle r R) ⊆ {v : ℝ | r≤|v| ∧ |v|≤2*R} := by
  have hR := hr.trans_le hrR
  apply closure_minimal _ ((isClosed_le continuous_const continuous_abs).inter (isClosed_le continuous_abs continuous_const))
  intro v hv
  constructor
  · by_contra hn
    have hv' : |v|≤r := (lt_of_not_ge hn).le
    exact hv (by rw [middle,low_one hR (hv'.trans hrR),low_one hr hv',sub_self])
  · by_contra hn
    have hv' : 2*R≤|v| := (lt_of_not_ge hn).le
    exact hv (by rw [middle,low_zero hR hv',low_zero hr (by linarith),sub_self])

lemma norm_low (r v : ℝ) : ‖low r v‖≤1 := ShortSmallCutoff.norm_le_one _
lemma norm_high (R v : ℝ) : ‖high R v‖≤1 := ShortSmallCutoff.norm_complement_le_one _
lemma norm_middle (r R v : ℝ) : ‖middle r R v‖≤2 :=
  (norm_sub_le _ _).trans (by linarith [norm_low R v,norm_low r v])

/-- The full integral retains all three terms, including both nonstationary complements. -/
lemma integral_split {a : ℝ → ℂ} (ha : Continuous a) (hi : Integrable a) (r R σ ξ b : ℝ) :
    (∫ v : ℝ, a v*CarrierResidualPhase.osc σ ξ b v)=
      (∫ v : ℝ, low r v*a v*CarrierResidualPhase.osc σ ξ b v)+
      (∫ v : ℝ, middle r R v*a v*CarrierResidualPhase.osc σ ξ b v)+
      (∫ v : ℝ, high R v*a v*CarrierResidualPhase.osc σ ξ b v) := by
  have hc (f : ℝ → ℂ) (hf : Continuous f) (hbound : ∀ v, ‖f v‖≤2) :
      Integrable (fun v => f v*a v*CarrierResidualPhase.osc σ ξ b v) := by
    apply (hi.norm.const_mul 2).mono' ((hf.mul ha).mul (CarrierResidualPhase.continuous_osc σ ξ b)).aestronglyMeasurable
    filter_upwards [] with v
    change ‖f v*a v*CarrierResidualPhase.osc σ ξ b v‖≤2*‖a v‖
    rw [norm_mul,norm_mul,CarrierResidualPhase.norm_osc,mul_one]
    exact mul_le_mul_of_nonneg_right (hbound v) (norm_nonneg _)
  have hl := hc (low r) (smooth_low r).continuous (fun v => (norm_low r v).trans (by norm_num))
  have hm := hc (middle r R) (smooth_middle r R).continuous (norm_middle r R)
  have hh := hc (high R) (smooth_high R).continuous (fun v => (norm_high R v).trans (by norm_num))
  have he1 := integral_add (hl.add hm) hh
  have he2 := integral_add hl hm
  dsimp only [Pi.add_apply] at he1 he2
  rw [←he2,←he1]
  apply integral_congr_ae
  filter_upwards [] with v
  have h := partition r R v
  linear_combination -(a v*CarrierResidualPhase.osc σ ξ b v)*h

/-- Explicit finite derivative envelopes for the actual rescaled smooth cutoff. -/
lemma exists_low_jet_bound (n : ℕ) : ∃ C : ℝ, 0<C ∧ ∀ r : ℝ, 0<r →
    ∀ j≤n, ∀ v : ℝ, ‖iteratedDeriv j (low r) v‖≤C/r^j := by
  obtain ⟨C,hC,hb⟩ := ShortSmallCutoff.exists_derivative_bound n
  refine ⟨C,hC,?_⟩
  intro r hr j hj v
  have he : low r=(fun v : ℝ => ShortSmallCutoff.cutoff (r⁻¹*v)) := by funext v;unfold low;congr 1;ring
  rw [he,iteratedDeriv_comp_const_smul (ShortSmallCutoff.smooth.of_le (by simp)) (r⁻¹),norm_smul,
    Real.norm_eq_abs,abs_pow,abs_of_pos (inv_pos.mpr hr)]
  exact (mul_le_mul_of_nonneg_left (hb j hj _) (by positivity)).trans_eq (by rw [inv_pow,div_eq_mul_inv];ring)

/-- Every cutoff in the exact partition has an explicit finite derivative envelope, including
both transition costs r^-1 and R^-1. -/
lemma exists_partition_jet_bound (n : ℕ) : ∃ C : ℝ, 0<C ∧ ∀ r R : ℝ, 0<r → 0<R →
    ∀ j≤n, ∀ v : ℝ,
      ‖iteratedDeriv j (low r) v‖≤C*(1+1/r+1/R)^j ∧
      ‖iteratedDeriv j (middle r R) v‖≤C*(1+1/r+1/R)^j ∧
      ‖iteratedDeriv j (high R) v‖≤C*(1+1/r+1/R)^j := by
  obtain ⟨A,hA,hb⟩ := exists_low_jet_bound n
  refine ⟨2*A+1,by positivity,?_⟩
  intro r R hr hR j hj v
  let K : ℝ := 1+1/r+1/R
  have hK : 1≤K := by dsimp [K];linarith [one_div_pos.mpr hr,one_div_pos.mpr hR]
  have hK0 : 0≤K := by linarith
  have hlow (s : ℝ) (hs : 0<s) (hsK : 1/s≤K) : ‖iteratedDeriv j (low s) v‖≤A*K^j := by
    apply (hb s hs j hj v).trans
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsK j) hA.le
    simpa only [one_div,inv_pow,div_eq_mul_inv,one_mul] using h
  have hl := hlow r hr (by dsimp [K];linarith [one_div_pos.mpr hr,one_div_pos.mpr hR])
  have hR' := hlow R hR (by dsimp [K];linarith [one_div_pos.mpr hr,one_div_pos.mpr hR])
  have hc : ‖iteratedDeriv j (fun _ : ℝ => (1:ℂ)) v‖≤K^j := by
    rw [iteratedDeriv_const]
    split_ifs <;> simp_all
  have hm : ‖iteratedDeriv j (middle r R) v‖≤2*A*K^j := by
    change ‖iteratedDeriv j (low R-low r) v‖≤2*A*K^j
    rw [iteratedDeriv_sub ((smooth_low R).contDiffAt.of_le (by simp)) ((smooth_low r).contDiffAt.of_le (by simp))]
    exact (norm_sub_le _ _).trans (by linarith)
  have hh : ‖iteratedDeriv j (high R) v‖≤(A+1)*K^j := by
    change ‖iteratedDeriv j ((fun _ : ℝ => (1:ℂ))-low R) v‖≤(A+1)*K^j
    rw [iteratedDeriv_sub (contDiff_const.contDiffAt) ((smooth_low R).contDiffAt.of_le (by simp))]
    exact (norm_sub_le _ _).trans (by linarith)
  exact ⟨hl.trans (by gcongr;linarith),hm.trans (by gcongr;linarith),hh.trans (by gcongr;linarith)⟩

end DirichletWeylBound.CarrierSmoothPartition
