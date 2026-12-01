module
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option maxSynthPendingDepth 3

noncomputable section
@[expose] public section
namespace DirichletWeylBound.ExponentialPrimitive
open Filter MeasureTheory Set
open scoped Topology

lemma intervalIntegrable {h : ℝ → ℂ} {Y a b : ℝ} (hc : ContinuousOn h (Ici Y))
    (ha : Y ≤ a) (hb : Y ≤ b) : IntervalIntegrable h volume a b :=
  (hc.mono (fun _ hu => le_trans (le_min ha hb) hu.1)).intervalIntegrable

lemma integral_exp {k : ℝ} (hk : 0 < k) (a b : ℝ) :
    (∫ u in a..b, Real.exp (k*u)) = (Real.exp (k*b)-Real.exp (k*a))/k := by
  have hd (u : ℝ) : HasDerivAt (fun u : ℝ => Real.exp (k*u)/k) (Real.exp (k*u)) u := by
    refine (((hasDerivAt_id u).const_mul k).exp.div_const k).congr_deriv ?_
    simp [hk.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u) ((show Continuous (fun u : ℝ => Real.exp (k*u)) by fun_prop).intervalIntegrable a b)]
  ring

lemma exp_decay {k : ℝ} (hk : 0 < k) :
    Tendsto (fun y : ℝ => Real.exp (-(k*y))) atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp (Tendsto.const_mul_atTop hk tendsto_id)

lemma scaled_tail_bound {h : ℝ → ℂ} {k δ T y : ℝ} (hk : 0 < k) (hδ : 0 ≤ δ) (hy : T ≤ y)
    (hb : ∀ u, T ≤ u → ‖h u‖ ≤ δ*Real.exp (k*u)) :
    ‖(Real.exp (-(k*y)) : ℂ)*(∫ u in T..y, h u)‖ ≤ δ/k := by
  have hi := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (f := h) hy
    (Eventually.of_forall (fun u hu => hb u hu.1.le))
    ((show Continuous (fun u : ℝ => δ*Real.exp (k*u)) by fun_prop).intervalIntegrable T y)
  rw [intervalIntegral.integral_const_mul,integral_exp hk] at hi
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ Real.exp (-(k*y))*(δ*((Real.exp (k*y)-Real.exp (k*T))/k)) := mul_le_mul_of_nonneg_left hi (Real.exp_pos _).le
    _ ≤ Real.exp (-(k*y))*(δ*(Real.exp (k*y)/k)) := by gcongr; exact sub_le_self _ (Real.exp_pos _).le
    _ = δ/k := by rw [Real.exp_neg]; field_simp

/-- A vanishing exponentially normalized integrand has a vanishing normalized primitive. -/
theorem tendsto_integral_zero {h : ℝ → ℂ} {k Y : ℝ} (hk : 0 < k)
    (hc : ContinuousOn h (Ici Y))
    (hl : Tendsto (fun y : ℝ => (Real.exp (-(k*y)) : ℂ)*h y) atTop (𝓝 0)) :
    Tendsto (fun y : ℝ => (Real.exp (-(k*y)) : ℂ)*(∫ u in Y..y, h u)) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hd : 0 < ε*k/2 := by positivity
  obtain ⟨T0,hT0⟩ := (Metric.tendsto_atTop.mp hl) (ε*k/2) hd
  let T := max Y T0
  have hYT : Y ≤ T := le_max_left _ _
  have hb (u : ℝ) (hu : T ≤ u) : ‖h u‖ ≤ (ε*k/2)*Real.exp (k*u) := by
    have hh := (hT0 u (le_trans (le_max_right _ _) hu)).le
    simp only [dist_zero_right,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] at hh
    rw [Real.exp_neg,inv_mul_eq_div] at hh
    exact (div_le_iff₀ (Real.exp_pos _)).mp hh
  have hi0 : Tendsto (fun y : ℝ => (Real.exp (-(k*y)) : ℂ)*(∫ u in Y..T, h u)) atTop (𝓝 0) := by
    simpa only [Complex.ofReal_zero,zero_mul,Function.comp_apply] using
      (Complex.continuous_ofReal.continuousAt.tendsto.comp (exp_decay hk)).mul_const (∫u in Y..T,h u)
  obtain ⟨N,hN⟩ := (Metric.tendsto_atTop.mp hi0) (ε/2) (by positivity)
  refine ⟨max T N,fun y hy => ?_⟩
  have hTy := le_trans (le_max_left _ _) hy
  have hYy := hYT.trans hTy
  rw [dist_zero_right,← intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable hc le_rfl hYT) (intervalIntegrable hc hYT hYy),mul_add]
  have htail := scaled_tail_bound hk hd.le hTy hb
  have hinit := hN y (le_trans (le_max_right _ _) hy)
  rw [dist_zero_right] at hinit
  have he : (ε*k/2)/k=ε/2 := by field_simp
  rw [he] at htail
  exact (norm_add_le _ _).trans_lt (by linarith)

lemma model_integral {k : ℝ} (hk : 0 < k) (L : ℂ) (Y y : ℝ) :
    (∫u in Y..y, (Real.exp (k*u) : ℂ)*L) =
      (((Real.exp (k*y)-Real.exp (k*Y))/k : ℝ) : ℂ)*L := by
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_ofReal,integral_exp hk]

lemma tendsto_model_integral {k : ℝ} (hk : 0 < k) (L : ℂ) (Y : ℝ) :
    Tendsto (fun y : ℝ => (Real.exp (-(k*y)) : ℂ)*(∫u in Y..y, (Real.exp (k*u) : ℂ)*L))
      atTop (𝓝 (L/(k : ℂ))) := by
  have hz := (Complex.continuous_ofReal.continuousAt.tendsto.comp (exp_decay hk)).mul_const (Real.exp (k*Y) : ℂ)
  have h := (((tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℂ)) atTop (𝓝 1)).sub hz).mul_const L).div_const (k : ℂ)
  simp only [Complex.ofReal_zero,zero_mul,sub_zero,one_mul] at h
  apply h.congr
  intro y
  rw [model_integral hk]
  simp only [Function.comp_apply,Complex.ofReal_div,Complex.ofReal_sub]
  rw [Real.exp_neg,Complex.ofReal_inv]
  have he : (Real.exp (k*y) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  field_simp

/-- Exponential averaging of an actual primitive, proved from a small-error tail bound. -/
theorem tendsto_integral {h : ℝ → ℂ} {k Y : ℝ} {L : ℂ} (hk : 0 < k)
    (hc : ContinuousOn h (Ici Y))
    (hl : Tendsto (fun y : ℝ => (Real.exp (-(k*y)) : ℂ)*h y) atTop (𝓝 L)) :
    Tendsto (fun y : ℝ => (Real.exp (-(k*y)) : ℂ)*(∫ u in Y..y, h u)) atTop (𝓝 (L/(k : ℂ))) := by
  let d : ℝ → ℂ := fun y => h y-(Real.exp (k*y) : ℂ)*L
  have hmc : Continuous (fun y : ℝ => (Real.exp (k*y) : ℂ)*L) := by fun_prop
  have hdc : ContinuousOn d (Ici Y) := hc.sub hmc.continuousOn
  have hdz : Tendsto (fun y : ℝ => (Real.exp (-(k*y)) : ℂ)*d y) atTop (𝓝 0) := by
    have he := hl.sub_const L
    rw [sub_self] at he
    apply he.congr
    intro y
    dsimp [d]
    rw [Real.exp_neg,Complex.ofReal_inv]
    have he : (Real.exp (k*y) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
    field_simp
  have h := (tendsto_integral_zero hk hdc hdz).add (tendsto_model_integral hk L Y)
  simp only [zero_add] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop Y] with y hy
  dsimp [d]
  rw [intervalIntegral.integral_sub (intervalIntegrable hc le_rfl hy) (hmc.intervalIntegrable Y y)]
  ring

end DirichletWeylBound.ExponentialPrimitive
