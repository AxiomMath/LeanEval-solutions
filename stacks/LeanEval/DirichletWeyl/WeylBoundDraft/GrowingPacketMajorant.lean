module
public import LeanEval.DirichletWeyl.WeylBoundDraft.CenteredExponentialMoments
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.GrowingPacketMajorant
open Real MeasureTheory Set Filter CenteredExponentialMoments
open scoped Topology

lemma integrable_scaled (n : ℕ) (b : ℝ) {Δ : ℝ} (hΔ : 0<Δ) :
    Integrable (fun t : ℝ => base n ((t-b)/Δ)) :=
  ((integrable_base n).comp_div hΔ.ne').comp_sub_right b

lemma tendsto_scaled (n : ℕ) (b : ℝ) {Δ : ℝ} (hΔ : 0<Δ) :
    Tendsto (fun t : ℝ => base n ((t-b)/Δ)) atTop (𝓝 0) ∧
    Tendsto (fun t : ℝ => base n ((t-b)/Δ)) atBot (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => t-b) atTop atTop := by
    simpa only [sub_eq_add_neg,id_eq] using tendsto_atTop_add_const_right atTop (-b) tendsto_id
  have hb : Tendsto (fun t : ℝ => t-b) atBot atBot := by
    simpa only [sub_eq_add_neg,id_eq] using tendsto_atBot_add_const_right atBot (-b) tendsto_id
  exact ⟨(tendsto_base n).comp ((ht.atTop_div_const hΔ).mono_right atTop_le_cocompact),
    (tendsto_base n).comp ((hb.atBot_div_const hΔ).mono_right atBot_le_cocompact)⟩

lemma center_height {T Δ b : ℝ} (hT : 1≤T) (hΔ : 0<Δ) (hΔT : Δ≤T)
    (hb : |b|≤T) (t : ℝ) : 1+|t| ≤ 2*T*(1+|(t-b)/Δ|) := by
  have ht : |t|≤Δ*|(t-b)/Δ|+|b| := by
    rw [abs_div,abs_of_pos hΔ,mul_div_cancel₀ _ hΔ.ne']
    simpa using abs_add_le (t-b) b
  nlinarith [abs_nonneg ((t-b)/Δ),mul_le_mul_of_nonneg_right hΔT (abs_nonneg ((t-b)/Δ))]

lemma center_moment {Δ : ℝ} (hΔ : 1≤Δ) (b t : ℝ) :
    1+|t-b| ≤ Δ*(1+|(t-b)/Δ|) := by
  have hΔ0 : 0<Δ := by linarith
  rw [abs_div,abs_of_pos hΔ0,mul_add,mul_one,mul_div_cancel₀ _ hΔ0.ne']
  linarith

/-- The actual sech tail retains half its exponential for integration. -/
lemma base_remote_le (n : ℕ) {R u : ℝ} (hu : R≤|u|) :
    base n u ≤ 2^n*Real.exp (-R/2)*base n (u/2) := by
  have he : Real.exp (-|u|)≤Real.exp (-R/2)*Real.exp (-|u/2|) := by
    rw [← Real.exp_add,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    apply Real.exp_le_exp.mpr
    linarith
  have hp : (1+|u|)^n≤2^n*(1+|u/2|)^n := by
    rw [← mul_pow,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    gcongr
    linarith [abs_nonneg u]
  exact (mul_le_mul he hp (by positivity) (by positivity)).trans_eq (by unfold base;ring)

lemma base_close_le (n : ℕ) {u x : ℝ} (h : |x-u|≤1) :
    base n x≤Real.exp 1*2^n*base n u := by
  have hx : |x|≤|u|+1 := by
    have := abs_add_le (x-u) u
    simpa only [sub_add_cancel] using this.trans (by linarith)
  have hu : |u|≤|x|+1 := by
    have hh := abs_sub_le x u
    have := abs_add_le (u-x) x
    rw [abs_sub_comm u x] at this
    simpa only [sub_add_cancel] using this.trans (by linarith)
  have he : Real.exp (-|x|)≤Real.exp 1*Real.exp (-|u|) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hp : (1+|x|)^n≤2^n*(1+|u|)^n := by
    rw [← mul_pow]
    gcongr
    linarith [abs_nonneg u]
  exact (mul_le_mul he hp (by positivity) (by positivity)).trans_eq (by unfold base;ring)

end DirichletWeylBound.GrowingPacketMajorant
