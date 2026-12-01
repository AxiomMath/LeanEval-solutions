module
public import LeanEval.DirichletWeyl.WeylBoundDraft.KLSpectralPair

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.KLSpectralPacketLimit
open Complex Set Filter MeasureTheory
open scoped Topology

def weight (t : ℝ) : ℝ := t*Real.sinh (Real.pi*t)
def weighted (h : ℝ → ℂ) (t : ℝ) : ℂ := (weight t:ℂ)*h t

lemma continuous_weighted {h : ℝ → ℂ} (hh : Continuous h) : Continuous (weighted h) := by
  unfold weighted weight
  fun_prop

lemma compact_weighted {h : ℝ → ℂ} (hh : HasCompactSupport h) : HasCompactSupport (weighted h) := hh.mul_left

lemma support_weighted (h : ℝ → ℂ) : Function.support (weighted h)⊆Function.support h := by
  intro t ht
  by_contra hh
  simp only [Function.mem_support,not_not] at hh
  simp [weighted,hh] at ht

lemma norm_sq_weighted (h : ℝ → ℂ) (t : ℝ) : ‖weighted h t‖^2=weight t^2*‖h t‖^2 := by
  simp only [weighted,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]

lemma weight_pos {t : ℝ} (ht : 0<t) : 0<weight t :=
  mul_pos ht (Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos ht))

lemma diagonal {a b : ℝ} (ha : 0<a) {h : ℝ → ℂ} (hs : Function.support h⊆Icc a b) (t : ℝ) :
    weighted h t*((2:ℂ)*(KLCompactGamma.factor 0 t:ℂ)*starRingEnd ℂ (weighted h t))=
      (2*Real.pi:ℂ)*((weight t*‖h t‖^2:ℝ):ℂ) := by
  by_cases ht : h t=0
  · simp [weighted,ht]
  have htp : 0<t := ha.trans_le (hs ht).1
  have hm : KLCompactGamma.factor 0 t*weight t=Real.pi := by
    rw [KLCompactGamma.factor_zero htp]
    exact div_mul_cancel₀ _ (weight_pos htp).ne'
  calc
    _ = (2:ℂ)*(KLCompactGamma.factor 0 t:ℂ)*
        (weighted h t*starRingEnd ℂ (weighted h t)) := by ring
    _ = (2:ℂ)*(KLCompactGamma.factor 0 t:ℂ)*((‖weighted h t‖^2:ℝ):ℂ) := by
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
    _ = _ := by
      rw [norm_sq_weighted]
      have hmc := congrArg Complex.ofReal hm
      push_cast at hmc ⊢
      linear_combination 2*(weight t:ℂ)*(‖h t‖:ℂ)^2*hmc

/-- The genuine two-variable spectral Gamma kernel has the KL diagonal limit for compact packets. -/
theorem tendsto_packet {a b : ℝ} (ha : 0<a) {h : ℝ → ℂ}
    (hh : Continuous h) (hc : HasCompactSupport h) (hs : Function.support h⊆Icc a b) :
    Tendsto (fun e => (Real.pi/4:ℂ)*∫t:ℝ,weighted h t*
      KLSpectralKernel.slice e t (fun r => starRingEnd ℂ (weighted h r))) (𝓝[>] (0:ℝ))
      (𝓝 ((Real.pi^2/2:ℂ)*((∫t:ℝ,‖h t‖^2*weight t):ℝ))) := by
  have hw := continuous_weighted hh
  have hwc := compact_weighted hc
  have hws := (support_weighted h).trans hs
  have hg : Continuous (fun r => starRingEnd ℂ (weighted h r)) := Complex.continuous_conj.comp hw
  have hgc : HasCompactSupport (fun r => starRingEnd ℂ (weighted h r)) := hwc.comp_left (by simp)
  have hgs : Function.support (fun r => starRingEnd ℂ (weighted h r))⊆Icc a b := by
    intro r hr
    apply hws
    intro hz
    apply hr
    simp [hz]
  have hp := KLSpectralPair.tendsto_pair ha hw hwc hws hg hgc hgs
  simp_rw [diagonal ha hs] at hp
  rw [integral_const_mul] at hp
  have hlim := hp.const_mul (Real.pi/4:ℂ)
  convert hlim using 1
  congr 1
  have hcint : (∫t:ℝ,((weight t*‖h t‖^2:ℝ):ℂ))=(((∫t:ℝ,weight t*‖h t‖^2):ℝ):ℂ) :=
    integral_complex_ofReal (μ := volume)
  rw [hcint]
  have heq : (∫t:ℝ,weight t*‖h t‖^2)=(∫t:ℝ,‖h t‖^2*weight t) := by
    congr 1; funext t; ring
  rw [heq]
  ring

end DirichletWeylBound.KLSpectralPacketLimit
