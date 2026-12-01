module

public import LeanEval.DirichletWeyl.WeylBoundDraft.StripVerticalResidue
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.StripDecayResidue
open Complex MeasureTheory Filter Set Topology VerticalContour VerticalResidue

lemma integrable_majorant (C : ℝ) : Integrable (fun t : ℝ=>C/(1+|t|)^2) := by
  have hi : Integrable (fun t : ℝ=>(1+‖t‖)^(-((2:ℕ):ℝ))) :=
    integrable_one_add_norm (by norm_num)
  simpa only [Real.rpow_neg_natCast,zpow_neg,zpow_natCast,div_eq_mul_inv,Real.norm_eq_abs] using hi.const_mul C

lemma tendsto_majorant (C : ℝ) {l : Filter ℝ} (habs : Tendsto (fun t : ℝ=>|t|) l atTop) :
    Tendsto (fun t : ℝ=>C/(1+|t|)^2) l (𝓝 0) := by
  have h := (tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by norm_num : (2:ℕ)≠0)).comp
    ((tendsto_const_nhds (x:=(1:ℝ))).add_atTop habs))).const_mul C
  simpa only [div_eq_mul_inv,mul_zero,Function.comp_def] using h

lemma vertical_residue_of_decay (F : ℂ → ℂ) {c : ℝ} (hc : 0<c)
    (hF : DifferentiableOn ℂ F {z | z.re ∈ uIcc (-c) c})
    (hdecay : ∃ C : ℝ, 0<C ∧ ∀ x ∈ uIcc (-c) c, ∀ t : ℝ,
      ‖F ((x:ℂ)+(t:ℂ)*I)‖≤C/(1+|t|)^2) :
    verticalIntegral (fun z=>F z/z) c-verticalIntegral (fun z=>F z/z) (-c)=(2*Real.pi:ℂ)*F 0 := by
  obtain ⟨C,hC,hb⟩ := hdecay
  have hn (a t : ℝ) (ha : a ≠ 0) : (a:ℂ)+(t:ℂ)*I ≠ 0 := by
    intro he
    exact ha (by simpa using congrArg Complex.re he)
  have hcont (a : ℝ) (ha : a ∈ uIcc (-c) c) (ha0 : a ≠ 0) :
      Continuous (fun t : ℝ=>F ((a:ℂ)+(t:ℂ)*I)/((a:ℂ)+(t:ℂ)*I)) := by
    apply Continuous.div _ (by fun_prop) (fun t=>hn a t ha0)
    apply hF.continuousOn.comp_continuous (by fun_prop)
    intro t
    simpa using ha
  have hv (a : ℝ) (ha : a ∈ uIcc (-c) c) (he : |a|=c) :
      Integrable (fun t : ℝ=>F ((a:ℂ)+(t:ℂ)*I)/((a:ℂ)+(t:ℂ)*I)) := by
    have ha0 : a ≠ 0 := by intro hz; simp [hz] at he; linarith
    apply (integrable_majorant (C/c)).mono' (hcont a ha ha0).aestronglyMeasurable
    filter_upwards [] with t
    have hn : c≤‖(a:ℂ)+(t:ℂ)*I‖ := by simpa [he] using Complex.abs_re_le_norm ((a:ℂ)+(t:ℂ)*I)
    rw [norm_div]
    calc
      _ ≤ (C/(1+|t|)^2)/c := div_le_div₀ (by positivity) (hb a ha t) hc hn
      _ = _ := by ring
  have hhor {l : Filter ℝ} (habs : Tendsto (fun t : ℝ=>|t|) l atTop) :
      Tendsto (horizontalIntegral (fun z=>F z/z) (-c) c) l (𝓝 0) := by
    apply squeeze_zero_norm'
    · filter_upwards [habs.eventually_ge_atTop 1] with t ht
      apply norm_horizontalIntegral_le (fun z=>F z/z) (-c) c t (fun t=>C/(1+|t|)^2)
      intro x hx
      have hn : 1≤‖(x:ℂ)+(t:ℂ)*I‖ := ht.trans (by simpa using Complex.abs_im_le_norm ((x:ℂ)+(t:ℂ)*I))
      rw [norm_div]
      exact (div_le_div₀ (by positivity) (hb x hx t) (by norm_num : (0:ℝ)<1) hn).trans_eq (div_one _)
    · simpa only [zero_mul] using (tendsto_majorant C habs).mul_const |c-(-c)|
  exact StripVerticalResidue.vertical_residue_formula F c hc hF
    (hv c right_mem_uIcc (abs_of_pos hc)) (by simpa only [Complex.ofReal_neg] using hv (-c) left_mem_uIcc (by simp [abs_of_pos hc]))
    (hhor tendsto_abs_atTop_atTop) (hhor tendsto_abs_atBot_atTop)

end DirichletWeylBound.StripDecayResidue
