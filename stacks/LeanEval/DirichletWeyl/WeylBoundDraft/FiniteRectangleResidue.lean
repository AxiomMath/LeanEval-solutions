module

public import LeanEval.DirichletWeyl.WeylBoundDraft.StripVerticalResidue

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FiniteRectangleResidue
open Complex MeasureTheory Filter Set VerticalContour VerticalResidue
open scoped Topology

/-- The positively oriented rectangle boundary, with vertical sides parametrized by dt. -/
def boundary (f : ℂ → ℂ) (c T : ℝ) : ℂ :=
  horizontalIntegral f (-c) c (-T) - horizontalIntegral f (-c) c T +
    I * ∫ t in -T..T, f ((c : ℂ) + (t : ℂ)*I) - f ((-c : ℂ) + (t : ℂ)*I)

lemma boundary_eq_zero (G : ℂ → ℂ) (c T : ℝ)
    (hG : DifferentiableOn ℂ G {z | z.re ∈ uIcc (-c) c}) : boundary G c T=0 := by
  have hcont (x : ℝ) (hx : x ∈ uIcc (-c) c) :
      Continuous (fun t : ℝ=>G ((x : ℂ)+(t : ℂ)*I)) := by
    apply hG.continuousOn.comp_continuous (by fun_prop)
    intro t
    simpa using hx
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn G
    ((-c : ℂ)+(-T : ℝ)*I) ((c : ℂ)+(T : ℂ)*I) (hG.mono (fun z hz=>by simpa using hz.1))
  have hia : IntervalIntegrable (fun t : ℝ=>G ((-c : ℝ)+(t : ℂ)*I)) volume (-T) T :=
    (hcont (-c) left_mem_uIcc).intervalIntegrable (-T) T
  have hib : IntervalIntegrable (fun t : ℝ=>G ((c : ℂ)+(t : ℂ)*I)) volume (-T) T :=
    (hcont c right_mem_uIcc).intervalIntegrable (-T) T
  unfold boundary
  simp only [Complex.ofReal_neg] at hia
  rw [intervalIntegral.integral_sub hib hia]
  simpa [horizontalIntegral,smul_eq_mul,mul_sub,sub_eq_add_neg,add_assoc,mul_add,mul_neg] using h

lemma boundary_congr {f g : ℂ → ℂ} {c T : ℝ} (hc : 0<c) (hT : T ≠ 0)
    (he : ∀ z ≠ 0, f z=g z) : boundary f c T=boundary g c T := by
  have hh (t : ℝ) (ht : t ≠ 0) : horizontalIntegral f (-c) c t=horizontalIntegral g (-c) c t := by
    unfold horizontalIntegral
    apply intervalIntegral.integral_congr
    intro x hx
    apply he
    intro hz
    exact ht (by simpa using congrArg Complex.im hz)
  have hv : (∫ t in -T..T, f ((c : ℂ)+(t : ℂ)*I)-f ((-c : ℂ)+(t : ℂ)*I))=
      ∫ t in -T..T, g ((c : ℂ)+(t : ℂ)*I)-g ((-c : ℂ)+(t : ℂ)*I) := by
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp only
    congr 1
    · apply he
      intro hz
      exact hc.ne' (by simpa using congrArg Complex.re hz)
    · apply he
      intro hz
      exact hc.ne' (by simpa using congrArg Complex.re hz)
  unfold boundary
  rw [hh (-T) (neg_ne_zero.mpr hT),hh T hT,hv]

lemma boundary_quotient (F : ℂ → ℂ) {c T : ℝ} (hc : 0<c) (hT : T ≠ 0)
    (hF : DifferentiableOn ℂ F {z | z.re ∈ uIcc (-c) c}) :
    boundary (fun z=>F z/z) c T=F 0*boundary (fun z : ℂ=>z⁻¹) c T := by
  have hnhood : {z : ℂ | z.re ∈ uIcc (-c) c} ∈ 𝓝 (0 : ℂ) := by
    have hn := (isOpen_Ioo.preimage Complex.continuous_re).mem_nhds
      (show (0 : ℂ) ∈ Complex.re ⁻¹' Ioo (-c) c by simpa using And.intro (neg_lt_zero.mpr hc) hc)
    apply Filter.mem_of_superset hn
    intro z hz
    rw [uIcc_of_le (by linarith : -c ≤ c)]
    exact ⟨hz.1.le,hz.2.le⟩
  have hG := (Complex.differentiableOn_dslope hnhood).mpr hF
  have hn (a t : ℝ) (ha : a ≠ 0) : (a : ℂ)+(t : ℂ)*I ≠ 0 := by
    intro he
    exact ha (by simpa using congrArg Complex.re he)
  have hcont (a : ℝ) (ha : a ∈ uIcc (-c) c) (ha0 : a ≠ 0) :
      Continuous (fun t : ℝ=>F ((a : ℂ)+(t : ℂ)*I)/((a : ℂ)+(t : ℂ)*I)) := by
    apply Continuous.div _ (by fun_prop) (fun t=>hn a t ha0)
    apply hF.continuousOn.comp_continuous (by fun_prop)
    intro t
    simpa using ha
  have hplus : IntervalIntegrable (fun t : ℝ=>F ((c : ℂ)+(t : ℂ)*I)/((c : ℂ)+(t : ℂ)*I)) volume (-T) T :=
    (hcont c right_mem_uIcc hc.ne').intervalIntegrable (-T) T
  have hminus : IntervalIntegrable (fun t : ℝ=>F ((-c : ℝ)+(t : ℂ)*I)/((-c : ℝ)+(t : ℂ)*I)) volume (-T) T :=
    (hcont (-c) left_mem_uIcc (neg_ne_zero.mpr hc.ne')).intervalIntegrable (-T) T
  simp only [Complex.ofReal_neg] at hminus
  have hi : IntervalIntegrable (fun t : ℝ=>((c : ℂ)+(t : ℂ)*I)⁻¹-
      ((-c : ℂ)+(t : ℂ)*I)⁻¹) volume (-T) T :=
    (integrable_inverse_pair hc).intervalIntegrable
  have hd (t : ℝ) : dslope F 0 ((c : ℂ)+(t : ℂ)*I)-dslope F 0 ((-c : ℂ)+(t : ℂ)*I)=
      (F ((c : ℂ)+(t : ℂ)*I)/((c : ℂ)+(t : ℂ)*I)-
        F ((-c : ℂ)+(t : ℂ)*I)/((-c : ℂ)+(t : ℂ)*I))-
      F 0*(((c : ℂ)+(t : ℂ)*I)⁻¹-((-c : ℂ)+(t : ℂ)*I)⁻¹) := by
    rw [dslope_zero_eq F (hn c t hc.ne'),
      dslope_zero_eq F (by simpa using hn (-c) t (neg_ne_zero.mpr hc.ne'))]
    ring
  have hz := boundary_eq_zero (dslope F 0) c T hG
  unfold boundary at hz ⊢
  rw [StripVerticalResidue.horizontal_dslope_eq F (-c) c (-T) hF (neg_ne_zero.mpr hT),
    StripVerticalResidue.horizontal_dslope_eq F (-c) c T hF hT] at hz
  simp_rw [hd] at hz
  rw [intervalIntegral.integral_sub (hplus.sub hminus) (hi.const_mul (F 0)),
    intervalIntegral.integral_const_mul] at hz
  linear_combination hz

/-- The inverse contour has the expected limit, without any hypothesis on another kernel's growth. -/
lemma tendsto_boundary_inverse (c : ℝ) (hc : 0<c) :
    Tendsto (boundary (fun z : ℂ=>z⁻¹) c) atTop (𝓝 (I*(2*Real.pi:ℂ))) := by
  have hp := intervalIntegral_tendsto_integral (integrable_inverse_pair hc)
    tendsto_neg_atTop_atBot tendsto_id
  rw [integral_inverse_pair hc] at hp
  have ht := horizontal_inverse_tendsto_zero (-c) c tendsto_abs_atTop_atTop
  have hb := horizontal_inverse_tendsto_zero (-c) c tendsto_abs_atBot_atTop
  have hl := ((hb.comp tendsto_neg_atTop_atBot).sub ht).add
    ((tendsto_const_nhds (x:=I)).mul hp)
  change Tendsto (fun T=>boundary (fun z : ℂ=>z⁻¹) c T) atTop _
  simpa only [boundary,Function.comp_def,Complex.ofReal_neg,sub_self,zero_add,id_eq] using hl

end DirichletWeylBound.FiniteRectangleResidue
