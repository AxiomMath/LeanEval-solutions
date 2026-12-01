module

public import LeanEval.DirichletWeyl.WeylBoundDraft.VerticalResidue

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.StripVerticalResidue

open Complex MeasureTheory Filter Set VerticalContour VerticalResidue
open scoped Topology

/-- A rectangle argument needs integrability of the paired difference, not each side. -/
theorem integral_vertical_difference_eq_zero (G : ℂ → ℂ) (a b : ℝ)
    (hG : DifferentiableOn ℂ G {z | z.re ∈ Set.uIcc a b})
    (hpair : Integrable (fun t : ℝ =>
      G ((b : ℂ) + (t : ℂ) * I) - G ((a : ℂ) + (t : ℂ) * I)))
    (htop : Tendsto (horizontalIntegral G a b) atTop (𝓝 0))
    (hbot : Tendsto (horizontalIntegral G a b) atBot (𝓝 0)) :
    (∫ t : ℝ, G ((b : ℂ) + (t : ℂ) * I) - G ((a : ℂ) + (t : ℂ) * I)) = 0 := by
  have hcont (x : ℝ) (hx : x ∈ Set.uIcc a b) :
      Continuous (fun t : ℝ => G ((x : ℂ) + (t : ℂ) * I)) := by
    apply hG.continuousOn.comp_continuous (by fun_prop)
    intro t
    simpa using hx
  have hrect (T : ℝ) :
      horizontalIntegral G a b (-T) - horizontalIntegral G a b T +
        I * (∫ t in -T..T, G ((b : ℂ) + (t : ℂ) * I) -
          G ((a : ℂ) + (t : ℂ) * I)) = 0 := by
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn G
      ((a : ℂ) + (-T : ℝ) * I) ((b : ℂ) + (T : ℂ) * I) (hG.mono (fun z hz => by simpa using hz.1))
    have hia : IntervalIntegrable (fun t : ℝ => G ((a : ℂ) + (t : ℂ) * I)) volume (-T) T :=
      (hcont a Set.left_mem_uIcc).intervalIntegrable _ _
    have hib : IntervalIntegrable (fun t : ℝ => G ((b : ℂ) + (t : ℂ) * I)) volume (-T) T :=
      (hcont b Set.right_mem_uIcc).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hib hia]
    simpa [horizontalIntegral, smul_eq_mul, mul_sub, sub_eq_add_neg, add_assoc, mul_add, mul_neg] using h
  have hp := intervalIntegral_tendsto_integral hpair tendsto_neg_atTop_atBot tendsto_id
  have hlim := ((hbot.comp tendsto_neg_atTop_atBot).sub htop).add
    ((tendsto_const_nhds (x := I)).mul hp)
  have hz : (0 : ℂ) = I * (∫ t : ℝ, G ((b : ℂ) + (t : ℂ) * I) -
      G ((a : ℂ) + (t : ℂ) * I)) := by
    simpa only [sub_self, zero_add] using
      (tendsto_nhds_unique (by simpa only [Function.comp_apply, id_eq, hrect] using
        (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℂ)) atTop (𝓝 0))) hlim)
  exact (mul_eq_zero.mp hz.symm).resolve_left I_ne_zero

theorem horizontal_dslope_eq (F : ℂ → ℂ) (a b t : ℝ)
    (hF : DifferentiableOn ℂ F {z | z.re ∈ Set.uIcc a b}) (ht : t ≠ 0) :
    horizontalIntegral (dslope F 0) a b t =
      horizontalIntegral (fun z => F z / z) a b t -
        F 0 * horizontalIntegral (fun z : ℂ => z⁻¹) a b t := by
  have hn (x : ℝ) : (x : ℂ) + (t : ℂ) * I ≠ 0 := by
    intro he
    have hh := congrArg Complex.im he
    simp at hh
    exact ht hh
  have hl : Continuous (fun x : ℝ => (x : ℂ) + (t : ℂ) * I) := by fun_prop
  have hi := hl.inv₀ hn
  have hfc : ContinuousOn (fun x : ℝ => F ((x : ℂ) + (t : ℂ) * I)) (Set.uIcc a b) := by
    apply hF.continuousOn.comp hl.continuousOn
    intro x hx
    simpa using hx
  have hq := hfc.div hl.continuousOn (fun x _ => hn x)
  unfold horizontalIntegral
  simp_rw [dslope_zero_eq F (hn _)]
  have hqi : IntervalIntegrable (fun x : ℝ => F ((x : ℂ) + (t : ℂ) * I) /
      ((x : ℂ) + (t : ℂ) * I)) volume a b := hq.intervalIntegrable
  have hii : IntervalIntegrable (fun x : ℝ => F 0 * ((x : ℂ) + (t : ℂ) * I)⁻¹) volume a b :=
    (continuous_const.mul hi).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hqi hii, intervalIntegral.integral_const_mul]

theorem horizontal_dslope_tendsto_zero (F : ℂ → ℂ) (a b : ℝ)
    (hF : DifferentiableOn ℂ F {z | z.re ∈ Set.uIcc a b}) {l : Filter ℝ} (habs : Tendsto (fun t : ℝ => |t|) l atTop)
    (hlim : Tendsto (horizontalIntegral (fun z => F z / z) a b) l (𝓝 0)) :
    Tendsto (horizontalIntegral (dslope F 0) a b) l (𝓝 0) := by
  have hi := horizontal_inverse_tendsto_zero a b habs
  have h := hlim.sub ((tendsto_const_nhds (x := F 0)).mul hi)
  have he : ∀ᶠ t in l, horizontalIntegral (dslope F 0) a b t =
      horizontalIntegral (fun z => F z / z) a b t -
        F 0 * horizontalIntegral (fun z : ℂ => z⁻¹) a b t := by
    filter_upwards [habs.eventually_ne_atTop 0] with t ht
    exact horizontal_dslope_eq F a b t hF (fun he => ht (by simp [he]))
  have h' : Tendsto (fun t => horizontalIntegral (fun z => F z / z) a b t -
      F 0 * horizontalIntegral (fun z : ℂ => z⁻¹) a b t) l (𝓝 0) := by
    simpa only [mul_zero, sub_zero] using h
  exact h'.congr' (he.mono fun t ht => ht.symm)

/-- The simple-pole contour shift, normalized with dt on each vertical line. -/
theorem vertical_residue_formula (F : ℂ → ℂ) (c : ℝ) (hc : 0 < c)
    (hF : DifferentiableOn ℂ F {z | z.re ∈ Set.uIcc (-c) c})
    (hplus : Integrable (fun t : ℝ => F ((c : ℂ) + (t : ℂ) * I) /
      ((c : ℂ) + (t : ℂ) * I)))
    (hminus : Integrable (fun t : ℝ => F ((-c : ℂ) + (t : ℂ) * I) /
      ((-c : ℂ) + (t : ℂ) * I)))
    (htop : Tendsto (horizontalIntegral (fun z => F z / z) (-c) c) atTop (𝓝 0))
    (hbot : Tendsto (horizontalIntegral (fun z => F z / z) (-c) c) atBot (𝓝 0)) :
    verticalIntegral (fun z => F z / z) c - verticalIntegral (fun z => F z / z) (-c) =
      (2 * Real.pi : ℂ) * F 0 := by
  have hnhood : {z : ℂ | z.re ∈ Set.uIcc (-c) c} ∈ 𝓝 (0 : ℂ) := by
    have hn := (isOpen_Ioo.preimage Complex.continuous_re).mem_nhds
      (show (0 : ℂ) ∈ Complex.re ⁻¹' Ioo (-c) c by simpa using And.intro (neg_lt_zero.mpr hc) hc)
    apply Filter.mem_of_superset hn
    intro z hz
    rw [Set.uIcc_of_le (by linarith : -c ≤ c)]
    exact ⟨hz.1.le, hz.2.le⟩
  have hG : DifferentiableOn ℂ (dslope F 0) {z | z.re ∈ Set.uIcc (-c) c} :=
    (Complex.differentiableOn_dslope hnhood).mpr hF
  have hn (a t : ℝ) (ha : a ≠ 0) : (a : ℂ) + (t : ℂ) * I ≠ 0 := by
    intro he
    have hh := congrArg Complex.re he
    simp at hh
    exact ha hh
  have hdecomp (t : ℝ) :
      dslope F 0 ((c : ℂ) + (t : ℂ) * I) - dslope F 0 ((-c : ℂ) + (t : ℂ) * I) =
        (F ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I) -
          F ((-c : ℂ) + (t : ℂ) * I) / ((-c : ℂ) + (t : ℂ) * I)) -
        F 0 * (((c : ℂ) + (t : ℂ) * I)⁻¹ - ((-c : ℂ) + (t : ℂ) * I)⁻¹) := by
    rw [dslope_zero_eq F (hn c t hc.ne'),
      dslope_zero_eq F (by simpa using hn (-c) t (neg_ne_zero.mpr hc.ne'))]
    ring
  have hint := (hplus.sub hminus).sub ((integrable_inverse_pair hc).const_mul (F 0))
  have hpair : Integrable (fun t : ℝ => dslope F 0 ((c : ℂ) + (t : ℂ) * I) -
      dslope F 0 (((-c : ℝ) : ℂ) + (t : ℂ) * I)) := by
    simpa only [Complex.ofReal_neg] using
      hint.congr (Filter.Eventually.of_forall (fun t => (hdecomp t).symm))
  have hz := integral_vertical_difference_eq_zero (dslope F 0) (-c) c hG hpair
    (horizontal_dslope_tendsto_zero F (-c) c hF tendsto_abs_atTop_atTop htop)
    (horizontal_dslope_tendsto_zero F (-c) c hF tendsto_abs_atBot_atTop hbot)
  simp only [Complex.ofReal_neg] at hz
  simp_rw [hdecomp] at hz
  have hdiff : Integrable (fun t : ℝ =>
      F ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I) -
      F ((-c : ℂ) + (t : ℂ) * I) / ((-c : ℂ) + (t : ℂ) * I)) := hplus.sub hminus
  rw [integral_sub hdiff ((integrable_inverse_pair hc).const_mul (F 0)),
    integral_sub hplus hminus, integral_const_mul, integral_inverse_pair hc] at hz
  unfold verticalIntegral
  simp only [Complex.ofReal_neg]
  linear_combination hz

end DirichletWeylBound.StripVerticalResidue
