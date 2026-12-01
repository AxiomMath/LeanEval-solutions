module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BesselKLargeAsymptotic

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BesselKLargeAsymptotic
open Complex Filter
open scoped Topology

lemma tendsto_scaled_norm (ν : ℂ) :
    Tendsto (fun x : ℝ => (Real.sqrt x*Real.exp x)*‖BesselK.K ν x‖)
      atTop (𝓝 (Real.sqrt (Real.pi/2))) := by
  have h := (tendsto_scaled_K ν).norm
  simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le),
    abs_of_nonneg (Real.sqrt_nonneg _),abs_of_pos (Real.exp_pos _)] using h

/-- Positive two-sided exponential-over-square-root bounds for each fixed complex order. -/
theorem exists_norm_bounds (ν : ℂ) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      c*Real.exp (-x)/Real.sqrt x ≤ ‖BesselK.K ν x‖ ∧
      ‖BesselK.K ν x‖ ≤ C*Real.exp (-x)/Real.sqrt x := by
  let s := Real.sqrt (Real.pi/2)
  have hs : 0 < s := by dsimp [s]; positivity
  refine ⟨s/2,by positivity,2*s,by positivity,?_⟩
  have hb : ∀ᶠ x : ℝ in atTop,
      (Real.sqrt x*Real.exp x)*‖BesselK.K ν x‖ ∈ Set.Ioo (s/2) (2*s) :=
    (tendsto_scaled_norm ν).eventually (Ioo_mem_nhds (by change s/2<s;linarith) (by change s<2*s;linarith))
  filter_upwards [hb,eventually_gt_atTop (0 : ℝ)] with x hx hx0
  have hp : 0 < Real.sqrt x*Real.exp x := mul_pos (Real.sqrt_pos.mpr hx0) (Real.exp_pos _)
  have he (c : ℝ) : c*Real.exp (-x)/Real.sqrt x = c/(Real.sqrt x*Real.exp x) := by
    rw [Real.exp_neg]
    ring
  rw [he,he]
  exact ⟨(div_le_iff₀ hp).mpr (by simpa only [mul_comm] using hx.1.le),
    (le_div_iff₀ hp).mpr (by simpa only [mul_comm] using hx.2.le)⟩

/-- The genuine K integral is nonzero throughout a sufficiently far positive half-ray. -/
theorem eventually_ne_zero (ν : ℂ) : ∀ᶠ x : ℝ in atTop, BesselK.K ν x ≠ 0 := by
  obtain ⟨c,hc,C,hC,h⟩ := exists_norm_bounds ν
  filter_upwards [h,eventually_gt_atTop (0 : ℝ)] with x hx hx0
  have hp : 0 < c*Real.exp (-x)/Real.sqrt x := by positivity
  exact norm_pos_iff.mp (hp.trans_le hx.1)

end DirichletWeylBound.BesselKLargeAsymptotic
