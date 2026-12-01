module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GL2AFEWeightDerivative
public import LeanEval.DirichletWeyl.WeylBoundDraft.GammaFactorNegativeShift
public import LeanEval.DirichletWeyl.WeylBoundDraft.VerticalResidue

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.GL2AFEWeightResidue

open Complex MeasureTheory Filter Set VerticalContour VerticalResidue
open scoped Topology

theorem integral_vertical_difference_eq_zero_on (G : ℂ → ℂ) (a b : ℝ)
    (hG : DifferentiableOn ℂ G {z | z.re ∈ uIcc a b})
    (hpair : Integrable (fun t : ℝ =>
      G ((b : ℂ) + (t : ℂ) * I) - G ((a : ℂ) + (t : ℂ) * I)))
    (htop : Tendsto (horizontalIntegral G a b) atTop (𝓝 0))
    (hbot : Tendsto (horizontalIntegral G a b) atBot (𝓝 0)) :
    (∫ t : ℝ, G ((b : ℂ) + (t : ℂ) * I) - G ((a : ℂ) + (t : ℂ) * I)) = 0 := by
  have hrect (T : ℝ) :
      horizontalIntegral G a b (-T) - horizontalIntegral G a b T +
        I * (∫ t in -T..T, G ((b : ℂ) + (t : ℂ) * I) -
          G ((a : ℂ) + (t : ℂ) * I)) = 0 := by
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn G
      ((a : ℂ) + (-T : ℝ) * I) ((b : ℂ) + (T : ℂ) * I) (hG.mono (by intro z hz; simpa using hz.1))
    have hcont (x : ℝ) (hx : x ∈ uIcc a b) :
        Continuous (fun t : ℝ => G ((x : ℂ) + (t : ℂ) * I)) := by
      apply hG.continuousOn.comp_continuous (by fun_prop)
      intro t
      simpa using hx
    have hia : IntervalIntegrable (fun t : ℝ => G ((a : ℂ) + (t : ℂ) * I)) volume (-T) T :=
      (hcont a left_mem_uIcc).intervalIntegrable _ _
    have hib : IntervalIntegrable (fun t : ℝ => G ((b : ℂ) + (t : ℂ) * I)) volume (-T) T :=
      (hcont b right_mem_uIcc).intervalIntegrable _ _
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

theorem horizontal_dslope_eq_on (F : ℂ → ℂ) (a b t : ℝ)
    (hF : DifferentiableOn ℂ F {z | z.re ∈ uIcc a b}) (ht : t ≠ 0) :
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
  have hFc : ContinuousOn (fun x : ℝ => F ((x : ℂ) + (t : ℂ) * I)) (uIcc a b) := by
    apply hF.continuousOn.comp hl.continuousOn
    intro x hx
    simpa using hx
  have hq := hFc.div hl.continuousOn (fun x _ => hn x)
  unfold horizontalIntegral
  simp_rw [dslope_zero_eq F (hn _)]
  have hqi : IntervalIntegrable (fun x : ℝ => F ((x : ℂ) + (t : ℂ) * I) /
      ((x : ℂ) + (t : ℂ) * I)) volume a b := hq.intervalIntegrable
  have hii : IntervalIntegrable (fun x : ℝ => F 0 * ((x : ℂ) + (t : ℂ) * I)⁻¹) volume a b :=
    (continuous_const.mul hi).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hqi hii, intervalIntegral.integral_const_mul]

theorem horizontal_dslope_tendsto_zero_on (F : ℂ → ℂ) (a b : ℝ)
    (hF : DifferentiableOn ℂ F {z | z.re ∈ uIcc a b}) {l : Filter ℝ} (habs : Tendsto (fun t : ℝ => |t|) l atTop)
    (hlim : Tendsto (horizontalIntegral (fun z => F z / z) a b) l (𝓝 0)) :
    Tendsto (horizontalIntegral (dslope F 0) a b) l (𝓝 0) := by
  have hi := horizontal_inverse_tendsto_zero a b habs
  have h := hlim.sub ((tendsto_const_nhds (x := F 0)).mul hi)
  have he : ∀ᶠ t in l, horizontalIntegral (dslope F 0) a b t =
      horizontalIntegral (fun z => F z / z) a b t -
        F 0 * horizontalIntegral (fun z : ℂ => z⁻¹) a b t := by
    filter_upwards [habs.eventually_ne_atTop 0] with t ht
    exact horizontal_dslope_eq_on F a b t hF (fun he => ht (by simp [he]))
  have h' : Tendsto (fun t => horizontalIntegral (fun z => F z / z) a b t -
      F 0 * horizontalIntegral (fun z : ℂ => z⁻¹) a b t) l (𝓝 0) := by
    simpa only [mul_zero, sub_zero] using h
  exact h'.congr' (he.mono fun t ht => ht.symm)

theorem vertical_residue_formula_on (F : ℂ → ℂ) (c : ℝ) (hc : 0 < c)
    (hF : DifferentiableOn ℂ F {z | z.re ∈ uIcc (-c) c})
    (hplus : Integrable (fun t : ℝ => F ((c : ℂ) + (t : ℂ) * I) /
      ((c : ℂ) + (t : ℂ) * I)))
    (hminus : Integrable (fun t : ℝ => F ((-c : ℂ) + (t : ℂ) * I) /
      ((-c : ℂ) + (t : ℂ) * I)))
    (htop : Tendsto (horizontalIntegral (fun z => F z / z) (-c) c) atTop (𝓝 0))
    (hbot : Tendsto (horizontalIntegral (fun z => F z / z) (-c) c) atBot (𝓝 0)) :
    verticalIntegral (fun z => F z / z) c - verticalIntegral (fun z => F z / z) (-c) =
      (2 * Real.pi : ℂ) * F 0 := by
  have hs : {z : ℂ | z.re ∈ uIcc (-c) c} ∈ 𝓝 (0 : ℂ) := by
    apply Filter.mem_of_superset (continuous_re.continuousAt.preimage_mem_nhds
      (Ioo_mem_nhds (show -c < (0 : ℂ).re by simpa using neg_neg_of_pos hc)
        (show (0 : ℂ).re < c by simpa using hc)))
    intro z hz
    exact mem_uIcc.mpr (Or.inl ⟨hz.1.le, hz.2.le⟩)
  have hG : DifferentiableOn ℂ (dslope F 0) {z | z.re ∈ uIcc (-c) c} :=
    (Complex.differentiableOn_dslope hs).mpr hF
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
  have hz := integral_vertical_difference_eq_zero_on (dslope F 0) (-c) c hG hpair
    (horizontal_dslope_tendsto_zero_on F (-c) c hF tendsto_abs_atTop_atTop htop)
    (horizontal_dslope_tendsto_zero_on F (-c) c hF tendsto_abs_atBot_atTop hbot)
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

open GL2AFEWeight

noncomputable def numerator {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ)
    (t y : ℝ) (z : ℂ) : ℂ :=
  (y : ℂ) ^ (-z) * (pairRatio χ t z) ^ j * exp (((2 * j : ℕ) : ℂ) * z ^ 2)

theorem integrand_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (t y : ℝ) :
    GL2AFEWeight.integrand χ j t y = fun z => numerator χ j t y z / z := rfl

theorem numerator_zero {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (t y : ℝ) :
    numerator χ j t y 0 = 1 := by
  simp [numerator, pairRatio, AFEWeight.gammaFactor_critical_ne_zero]

theorem differentiableAt_numerator {q : ℕ} (χ : DirichletCharacter ℂ q)
    (j : ℕ) (t : ℝ) {y : ℝ} (hy : 0 < y) {z : ℂ} (hz : -(1 / 2 : ℝ) < z.re) :
    DifferentiableAt ℂ (numerator χ j t y) z := by
  have hg (u : ℝ) := (AFEWeight.differentiableAt_gammaFactor χ
    (s := AFEWeight.criticalPoint u + z)
    (by simp only [AFEWeight.criticalPoint, add_re, div_ofNat_re, one_re, mul_re,
      I_re, I_im, ofReal_re, ofReal_im]; linarith)).comp z
        (differentiableAt_const (AFEWeight.criticalPoint u) |>.add differentiableAt_id)
  have hp : DifferentiableAt ℂ (pairRatio χ t) z :=
    (hg t |>.div_const _).mul (hg (-t) |>.div_const _)
  have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  exact (((differentiableAt_id.neg).const_cpow (Or.inl hy0)).mul (hp.pow j)).mul
    (((differentiableAt_id.pow 2).const_mul ((2 * j : ℕ) : ℂ)).cexp)

theorem exists_gammaFactor_quarter_bound : ∃ K : ℝ, 0 < K ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ),
      (1 / 4 : ℝ) ≤ s.re → s.re ≤ 1 → ‖χ.gammaFactor s‖ ≤ K := by
  have hc : ContinuousOn Real.Gamma (Icc (1 / 8 : ℝ) 1) :=
    Real.differentiableOn_Gamma_Ioi.continuousOn.mono (by intro x hx; change 0 < x; linarith [hx.1])
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨max 1 K, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro q χ s hs0 hs1
  have hb (z : ℂ) (hz0 : (1 / 4 : ℝ) ≤ z.re) (hz1 : z.re ≤ 2) :
      ‖Gammaℝ z‖ ≤ max 1 K := by
    calc
      _ ≤ Real.Gamma (z.re / 2) := CompletedKernelGrowth.norm_GammaReal_le (by linarith)
      _ ≤ ‖Real.Gamma (z.re / 2)‖ := le_abs_self _
      _ ≤ K := hK _ ⟨by linarith, by linarith⟩
      _ ≤ _ := le_max_right _ _
  classical
  unfold DirichletCharacter.gammaFactor
  split_ifs
  · exact hb s hs0 (by linarith)
  · apply hb (s + 1) <;> simp only [add_re, one_re] <;> linarith

theorem norm_numerator {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (t : ℝ)
    {y : ℝ} (hy : 0 < y) (c v : ℝ) :
    ‖numerator χ j t y (AFEWeight.line c v)‖ =
      y ^ (-c) * ‖pairRatio χ t (AFEWeight.line c v)‖ ^ j *
        Real.exp (2 * (j : ℝ) * (c ^ 2 - v ^ 2)) := by
  rw [numerator, norm_mul, norm_mul, norm_pow,
    Complex.norm_cpow_eq_rpow_re_of_pos hy, Complex.norm_exp]
  congr 1
  · congr 1
    simp [AFEWeight.line]
  · congr 1
    simp [AFEWeight.line, pow_two]

theorem exists_numerator_strip_majorant {q : ℕ} (χ : DirichletCharacter ℂ q)
    (j : ℕ) (t : ℝ) {y δ : ℝ} (hy : 0 < y) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) :
    ∃ A : ℝ, 0 < A ∧ ∀ c ∈ Icc (-δ) δ, ∀ v : ℝ,
      ‖numerator χ j t y (AFEWeight.line c v)‖ ≤ A * envelope j 0 v := by
  obtain ⟨K, hK, hgamma⟩ := exists_gammaFactor_quarter_bound
  have hcont : Continuous (fun c : ℝ => y ^ (-c) * Real.exp (2 * (j : ℝ) * c ^ 2)) := by
    exact ((Real.continuous_const_rpow hy.ne').comp continuous_neg).mul (by fun_prop)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-δ) δ) hcont.continuousOn
  have hdp : 0 < ‖χ.gammaFactor (AFEWeight.criticalPoint t)‖ :=
    norm_pos_iff.mpr (AFEWeight.gammaFactor_critical_ne_zero χ t)
  have hdn : 0 < ‖χ.gammaFactor (AFEWeight.criticalPoint (-t))‖ :=
    norm_pos_iff.mpr (AFEWeight.gammaFactor_critical_ne_zero χ (-t))
  let B := (K / ‖χ.gammaFactor (AFEWeight.criticalPoint t)‖) *
    (K / ‖χ.gammaFactor (AFEWeight.criticalPoint (-t))‖)
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨(|M| + 1) * B ^ j, by positivity, ?_⟩
  intro c hc v
  have hg (u : ℝ) : ‖χ.gammaFactor (AFEWeight.criticalPoint u + AFEWeight.line c v)‖ ≤ K :=
    hgamma χ _ (by simp [AFEWeight.criticalPoint, AFEWeight.line]; linarith [hc.1])
      (by simp [AFEWeight.criticalPoint, AFEWeight.line]; linarith [hc.2])
  have hp : ‖pairRatio χ t (AFEWeight.line c v)‖ ≤ B :=
    norm_pairRatio_le χ t _ (by positivity)
      (by simpa only [div_mul_cancel₀ _ hdp.ne'] using hg t)
      (by simpa only [div_mul_cancel₀ _ hdn.ne'] using hg (-t))
  have hf : y ^ (-c) * Real.exp (2 * (j : ℝ) * c ^ 2) ≤ |M| + 1 := by
    calc
      _ ≤ ‖y ^ (-c) * Real.exp (2 * (j : ℝ) * c ^ 2)‖ := le_abs_self _
      _ ≤ M := hM c hc
      _ ≤ _ := by linarith [le_abs_self M]
  have he : Real.exp (-2 * (j : ℝ) * v ^ 2) ≤ envelope j 0 v := by
    simp only [envelope, pow_zero, one_mul]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (abs_nonneg v)]
  rw [norm_numerator χ j t hy,
    show 2 * (j : ℝ) * (c ^ 2 - v ^ 2) = 2 * (j : ℝ) * c ^ 2 + (-2 * (j : ℝ) * v ^ 2) by ring,
    Real.exp_add]
  calc
    _ = (y ^ (-c) * Real.exp (2 * (j : ℝ) * c ^ 2)) *
        ‖pairRatio χ t (AFEWeight.line c v)‖ ^ j * Real.exp (-2 * (j : ℝ) * v ^ 2) := by ring
    _ ≤ (|M| + 1) * B ^ j * envelope j 0 v := by gcongr

theorem continuous_negative_line {q : ℕ} (χ : DirichletCharacter ℂ q)
    (j : ℕ) (t : ℝ) {y δ : ℝ} (hy : 0 < y) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) :
    Continuous (fun v : ℝ => GL2AFEWeight.integrand χ j t y (AFEWeight.line (-δ) v)) := by
  have hc : Continuous (fun v : ℝ => numerator χ j t y (AFEWeight.line (-δ) v)) := by
    apply ContinuousOn.comp_continuous
      (s := {z : ℂ | -(1 / 2 : ℝ) < z.re})
      (fun z hz => (differentiableAt_numerator χ j t hy hz).continuousAt.continuousWithinAt)
      (by unfold AFEWeight.line; fun_prop)
    intro v
    simp only [mem_ofPred_eq, AFEWeight.line, add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im]
    linarith
  exact hc.div (by unfold AFEWeight.line; fun_prop) (fun v => by
    intro he
    have hr := congrArg Complex.re he
    simp [AFEWeight.line] at hr
    linarith)

theorem integrable_negative_line {q : ℕ} (χ : DirichletCharacter ℂ q)
    (j : ℕ) (hj : 1 ≤ j) (t : ℝ) {y δ : ℝ} (hy : 0 < y) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) :
    Integrable (fun v : ℝ => GL2AFEWeight.integrand χ j t y (AFEWeight.line (-δ) v)) := by
  obtain ⟨A, hA, hb⟩ := exists_numerator_strip_majorant χ j t hy hδ hδ'
  apply ((integrable_envelope j 0 hj).const_mul (A / δ)).mono'
    (continuous_negative_line χ j t hy hδ hδ').aestronglyMeasurable
  apply Eventually.of_forall
  intro v
  have hn : δ ≤ ‖AFEWeight.line (-δ) v‖ := by
    simpa [AFEWeight.line, abs_of_pos hδ] using Complex.abs_re_le_norm (AFEWeight.line (-δ) v)
  rw [integrand_eq, norm_div]
  calc
    _ ≤ (A * envelope j 0 v) / δ :=
      div_le_div₀ (mul_nonneg hA.le (envelope_nonneg j 0 v)) (hb (-δ) ⟨le_rfl, by linarith⟩ v) hδ hn
    _ = _ := by ring

theorem horizontal_integrand_tendsto {q : ℕ} (χ : DirichletCharacter ℂ q)
    (j : ℕ) (_hj : 1 ≤ j) (t : ℝ) {y δ : ℝ} (hy : 0 < y) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4)
    {l : Filter ℝ} (habs : Tendsto (fun v : ℝ => |v|) l atTop)
    (henv : Tendsto (envelope j 0) l (𝓝 0)) :
    Tendsto (horizontalIntegral (GL2AFEWeight.integrand χ j t y) (-δ) δ) l (𝓝 0) := by
  obtain ⟨A, hA, hb⟩ := exists_numerator_strip_majorant χ j t hy hδ hδ'
  apply squeeze_zero_norm'
  · filter_upwards [habs.eventually (eventually_ge_atTop (1 : ℝ))] with v hv
    apply norm_horizontalIntegral_le _ (-δ) δ v (fun v => A * envelope j 0 v)
    intro c hc
    rw [uIcc_of_le (by linarith : -δ ≤ δ)] at hc
    have hn : 1 ≤ ‖AFEWeight.line c v‖ := hv.trans (by
      simpa [AFEWeight.line] using Complex.abs_im_le_norm (AFEWeight.line c v))
    change ‖GL2AFEWeight.integrand χ j t y (AFEWeight.line c v)‖ ≤ _
    rw [integrand_eq, norm_div]
    exact (div_le_self (norm_nonneg _) hn).trans (hb c hc v)
  · simpa using (henv.const_mul A).mul_const |δ - -δ|

/-- Shifting the actual paired Gamma weight across its sole pole in the small strip. -/
theorem weight_sub_one_eq_negative_line {q : ℕ} (χ : DirichletCharacter ℂ q)
    (j : ℕ) (hj : 1 ≤ j) (t : ℝ) {y δ : ℝ} (hy : 0 < y) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) :
    weight χ j t y - 1 = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
      verticalIntegral (GL2AFEWeight.integrand χ j t y) (-δ) := by
  have hF : DifferentiableOn ℂ (numerator χ j t y) {z | z.re ∈ uIcc (-δ) δ} := by
    intro z hz
    rw [mem_ofPred_eq, uIcc_of_le (by linarith : -δ ≤ δ)] at hz
    exact (differentiableAt_numerator χ j t hy (by linarith [hz.1])).differentiableWithinAt
  have hp := integrable_line χ j hj t hy hδ
  have hn := integrable_negative_line χ j hj t hy hδ hδ'
  have he := envelope_tendsto j 0 hj
  have hr := vertical_residue_formula_on (numerator χ j t y) δ hδ hF hp (by simpa only [AFEWeight.line, ofReal_neg, integrand_eq] using hn)
    (horizontal_integrand_tendsto χ j hj t hy hδ hδ' tendsto_abs_atTop_atTop
      (he.mono_left atTop_le_cocompact))
    (horizontal_integrand_tendsto χ j hj t hy hδ hδ' tendsto_abs_atBot_atTop
      (he.mono_left atBot_le_cocompact))
  rw [numerator_zero, mul_one] at hr
  rw [weight_eq_line χ j hj t hy hδ]
  change verticalIntegral (GL2AFEWeight.integrand χ j t y) δ -
    verticalIntegral (GL2AFEWeight.integrand χ j t y) (-δ) = (2 * Real.pi : ℂ) at hr
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (show (2 : ℝ) * Real.pi ≠ 0 by positivity)
  have hi : (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * (2 * Real.pi : ℂ) = 1 := by
    push_cast
    exact inv_mul_cancel₀ hpi
  linear_combination (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * hr + hi

theorem norm_integrand_le_of_pair_bound_abs {q : ℕ} (χ : DirichletCharacter ℂ q)
    (j : ℕ) (t : ℝ) {y c B : ℝ} (hy : 0 < y) (hc : c ≠ 0) (hB : 0 ≤ B) (v : ℝ)
    (hpair : ‖pairRatio χ t (AFEWeight.line c v)‖ ^ j ≤ B) :
    ‖GL2AFEWeight.integrand χ j t y (AFEWeight.line c v)‖ ≤
      y ^ (-c) * B * Real.exp (2 * (j : ℝ) * c ^ 2) * Real.exp (-2 * (j : ℝ) * v ^ 2) / |c| := by
  rw [norm_integrand χ j t hy]
  have hn : |c| ≤ ‖AFEWeight.line c v‖ := by
    simpa [AFEWeight.line] using Complex.abs_re_le_norm (AFEWeight.line c v)
  calc
    _ ≤ (y ^ (-c) * B * Real.exp (2 * (j : ℝ) * (c ^ 2 - v ^ 2))) / ‖AFEWeight.line c v‖ := by gcongr
    _ ≤ (y ^ (-c) * B * Real.exp (2 * (j : ℝ) * (c ^ 2 - v ^ 2))) / |c| :=
      div_le_div_of_nonneg_left (by positivity) (abs_pos.mpr hc) hn
    _ = _ := by
      rw [show 2 * (j : ℝ) * (c ^ 2 - v ^ 2) =
        2 * (j : ℝ) * c ^ 2 + (-2 * (j : ℝ) * v ^ 2) by ring, Real.exp_add]
      ring

theorem exists_negative_line_bound (j : ℕ) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (t y : ℝ), 0 < y → ∀ v : ℝ,
      ‖GL2AFEWeight.integrand χ j t y (AFEWeight.line (-δ) v)‖ ≤
        C * (1 + |t|) ^ (-(j : ℝ) * δ) * y ^ δ * envelope j 0 v := by
  obtain ⟨C, hC, hshift⟩ := GammaFactorNegativeShift.exists_gammaFactor_negative_shift
  refine ⟨C ^ (2 * j) * Real.exp (2 * (j : ℝ) * δ ^ 2) / δ, by positivity, ?_⟩
  intro q χ t y hy v
  have hg (u v : ℝ) : ‖χ.gammaFactor (AFEWeight.criticalPoint u + AFEWeight.line (-δ) v)‖ ≤
      C * (1 + |u|) ^ (-δ / 2) * (1 + |v|) ^ 0 * Real.exp (6 * |v|) *
        ‖χ.gammaFactor (AFEWeight.criticalPoint u)‖ := by
    have ha : AFEWeight.criticalPoint u + AFEWeight.line (-δ) v =
        1 / 2 + I * u - (δ : ℂ) + I * v := by
      dsimp [AFEWeight.criticalPoint, AFEWeight.line]
      push_cast
      ring
    rw [ha, pow_zero, mul_one]
    exact hshift q χ δ u v hδ.le hδ'
  have hp := pair_shift_of_gamma_shift χ j 0 t hC.le hg v
  have hexp : -δ / 2 * ((2 * j : ℕ) : ℝ) = -(j : ℝ) * δ := by push_cast; ring
  simp only [hexp, mul_zero, pow_zero, mul_one] at hp
  have hb := norm_integrand_le_of_pair_bound_abs χ j t hy (neg_ne_zero.mpr hδ.ne')
    (B := C ^ (2 * j) * (1 + |t|) ^ (-(j : ℝ) * δ) * Real.exp (12 * (j : ℝ) * |v|))
    (by positivity) v hp
  simp only [neg_neg, neg_sq, abs_neg, abs_of_pos hδ] at hb
  calc
    _ ≤ y ^ δ * (C ^ (2 * j) * (1 + |t|) ^ (-(j : ℝ) * δ) * Real.exp (12 * (j : ℝ) * |v|)) *
        Real.exp (2 * (j : ℝ) * δ ^ 2) * Real.exp (-2 * (j : ℝ) * v ^ 2) / δ := hb
    _ = _ := by
      dsimp [envelope]
      rw [sub_eq_add_neg, Real.exp_add]
      simp only [pow_zero, one_mul, neg_mul]
      ring

/-- The residue remainder has the sharp negative height exponent, uniformly in every character. -/
theorem exists_weight_sub_one (j : ℕ) (hj : 1 ≤ j) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (t y : ℝ), 0 < y →
      ‖weight χ j t y - 1‖ ≤ C * (1 + |t|) ^ (-(j : ℝ) * δ) * y ^ δ := by
  obtain ⟨C, hC, hb⟩ := exists_negative_line_bound j δ hδ hδ'
  refine ⟨(2 * Real.pi)⁻¹ * C * (|∫ v : ℝ, envelope j 0 v| + 1), by positivity, ?_⟩
  intro q χ t y hy
  have hi : ‖verticalIntegral (GL2AFEWeight.integrand χ j t y) (-δ)‖ ≤
      (C * (1 + |t|) ^ (-(j : ℝ) * δ) * y ^ δ) * (∫ v : ℝ, envelope j 0 v) := by
    rw [← integral_const_mul]
    exact norm_integral_le_of_norm_le ((integrable_envelope j 0 hj).const_mul _)
      (Eventually.of_forall (hb q χ t y hy))
  rw [weight_sub_one_eq_negative_line χ j hj t hy hδ hδ', norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (2 * Real.pi)⁻¹)]
  calc
    _ ≤ (2 * Real.pi)⁻¹ * ((C * (1 + |t|) ^ (-(j : ℝ) * δ) * y ^ δ) *
        (∫ v : ℝ, envelope j 0 v)) := mul_le_mul_of_nonneg_left hi (by positivity)
    _ ≤ (2 * Real.pi)⁻¹ * ((C * (1 + |t|) ^ (-(j : ℝ) * δ) * y ^ δ) *
        (|∫ v : ℝ, envelope j 0 v| + 1)) := by
      gcongr
      exact (le_abs_self _).trans (by linarith)
    _ = _ := by ring

lemma scaled_rpow {H y : ℝ} (hH : 0 < H) (hy : 0 < y) (j : ℕ) (p : ℝ) :
    (y / H ^ j) ^ p = H ^ (-(j : ℝ) * p) * y ^ p := by
  rw [Real.div_rpow hy.le (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hH.le,
    show -(j : ℝ) * p = -((j : ℝ) * p) by ring, Real.rpow_neg hH.le]
  ring

lemma full_decay_of_two_bounds {x f C D δ A B : ℝ} (hx : 0 < x)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hδ : 0 ≤ δ) (hA : 0 ≤ A) (hAB : A ≤ B)
    (hsmall : f ≤ 1 + C * x ^ δ) (hlarge : f ≤ D * x ^ (-B)) :
    f ≤ (max (1 + C) D * 2 ^ A) * (1 + x) ^ (-A) := by
  have hx1 : 0 < 1 + x := by positivity
  have hK : 0 ≤ max (1 + C) D := le_trans (by positivity) (le_max_left _ _)
  have hb : f * (1 + x) ^ A ≤ max (1 + C) D * 2 ^ A := by
    rcases le_total x 1 with hxle | hxge
    · have hp : x ^ δ ≤ 1 := Real.rpow_le_one hx.le hxle hδ
      have hf : f ≤ 1 + C := by nlinarith [mul_le_mul_of_nonneg_left hp hC]
      have hw : (1 + x) ^ A ≤ (2 : ℝ) ^ A :=
        Real.rpow_le_rpow hx1.le (by linarith) hA
      exact mul_le_mul (hf.trans (le_max_left _ _)) hw (by positivity) hK
    · have hw : (1 + x) ^ A ≤ (2 : ℝ) ^ A * x ^ A := by
        rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hx.le]
        exact Real.rpow_le_rpow hx1.le (by linarith) hA
      have hp : x ^ (-B) * x ^ A ≤ 1 := by
        rw [← Real.rpow_add hx]
        exact Real.rpow_le_one_of_one_le_of_nonpos hxge (by linarith)
      calc
        _ ≤ (D * x ^ (-B)) * (2 ^ A * x ^ A) := mul_le_mul hlarge hw (by positivity) (by positivity)
        _ = (D * (x ^ (-B) * x ^ A)) * 2 ^ A := by ring
        _ ≤ D * 2 ^ A := by
          exact mul_le_mul_of_nonneg_right
            (by simpa using mul_le_mul_of_nonneg_left hp hD) (by positivity)
        _ ≤ max (1 + C) D * 2 ^ A := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hh := (le_div_iff₀ (Real.rpow_pos_of_pos hx1 A)).mpr hb
  simpa only [Real.rpow_neg hx1.le, div_eq_mul_inv] using hh

/-- Full rapid decay at the natural conductor scale, with no loss near zero. -/
theorem exists_weight_full_decay (j : ℕ) (hj : 1 ≤ j) (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (t y : ℝ), 0 < y →
      ‖weight χ j t y‖ ≤ C * (1 + y / (1 + |t|) ^ j) ^ (-A) := by
  obtain ⟨C, hC, hsmall⟩ := exists_weight_sub_one j hj (1 / 4) (by norm_num) le_rfl
  obtain ⟨n, hn⟩ := exists_nat_gt A
  let m : ℕ := n + 1
  have hm : 1 ≤ m := by omega
  have hAm : A ≤ 2 * (m : ℝ) := by dsimp [m]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨D, hD, hlarge⟩ := exists_weight_decay j hj m hm
  refine ⟨max (1 + C) D * 2 ^ A, by positivity, ?_⟩
  intro q χ t y hy
  have hH : 0 < 1 + |t| := by positivity
  have hs : ‖weight χ j t y‖ ≤ 1 + C * (y / (1 + |t|) ^ j) ^ (1 / 4 : ℝ) := by
    have hh : ‖weight χ j t y‖ ≤ ‖weight χ j t y - 1‖ + 1 := by
      simpa using norm_le_norm_sub_add (weight χ j t y) (1 : ℂ)
    rw [scaled_rpow hH hy]
    nlinarith [hsmall q χ t y hy]
  have hl : ‖weight χ j t y‖ ≤ D * (y / (1 + |t|) ^ j) ^ (-(2 * (m : ℝ))) := by
    rw [scaled_rpow hH hy]
    have he : -(j : ℝ) * -(2 * (m : ℝ)) = ((2 * j * m : ℕ) : ℝ) := by push_cast; ring
    rw [he, Real.rpow_natCast]
    simpa only [mul_assoc] using hlarge q χ t y hy
  exact full_decay_of_two_bounds (by positivity) hC.le hD.le (by norm_num) hA.le hAm hs hl

end DirichletWeylBound.GL2AFEWeightResidue
