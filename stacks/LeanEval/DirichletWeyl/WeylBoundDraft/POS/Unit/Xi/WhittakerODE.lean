module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.Whittaker

set_option maxSynthPendingDepth 3

/-!
# POS-Ξ S4a: the Whittaker function solves its ODE and decays

Writing `W_{κ,μ}(t) = t^{μ+1/2} e^{-t/2}/Γ(μ-κ+1/2) · I(t)`, `I(t) = ∫₀^∞ e^{-ts} s^p (1+s)^q ds`,
we differentiate under the integral sign and integrate by parts to get Kummer's equation
`t I'' + (p+q+2-t) I' - (p+1) I = 0`, from which `whOp (λ/4) Wh = 0` follows.
-/

@[expose] public section

noncomputable section

namespace DirichletWeylBound.POS.Unit.Xi

open MeasureTheory Set Filter Topology

/-- (copy of the lemma of the same shape in `WhittakerMellin`.) -/
lemma integrableOn_rpow_exp_neg' {p r : ℝ} (hp : 0 < p) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => t ^ (p - 1) * Real.exp (-(r * t))) (Ioi 0) := by
  have h := (integrableOn_Ioi_comp_mul_left_iff (fun x : ℝ => Real.exp (-x) * x ^ (p - 1)) 0 hr).2
    (by simpa using Real.GammaIntegral_convergent hp)
  have h2 := h.const_mul (r ^ (-(p - 1)))
  refine IntegrableOn.congr_fun h2 (fun t ht => ?_) measurableSet_Ioi
  have ht : 0 < t := ht
  rw [Real.mul_rpow hr.le ht.le, ← mul_assoc, mul_comm (r ^ (-(p - 1))), mul_assoc,
    ← mul_assoc (r ^ (-(p - 1)))]
  have : r ^ (-(p - 1)) * r ^ (p - 1) = 1 := by
    rw [← Real.rpow_add hr]; simp
  rw [this]; ring

/-- The weight `s^p (1+s)^q`. -/
def whG (p q : ℂ) (s : ℝ) : ℂ := (s : ℂ) ^ p * (1 + (s : ℂ)) ^ q

/-- The moments `∫₀^∞ e^{-ts} s^p (1+s)^q s^k ds`. -/
def whM (p q : ℂ) (k : ℕ) (t : ℝ) : ℂ :=
  ∫ s in Ioi (0 : ℝ), Complex.exp (-(t : ℂ) * s) * whG p q s * (s : ℂ) ^ k

lemma norm_whG (p q : ℂ) {s : ℝ} (hs : 0 < s) :
    ‖whG p q s‖ = s ^ p.re * (1 + s) ^ q.re := by
  unfold whG
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hs,
    show (1 + (s : ℂ)) = ((1 + s : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]

lemma norm_whG_integrand (p q : ℂ) (c : ℝ) (k : ℕ) {s : ℝ} (hs : 0 < s) :
    ‖Complex.exp (-(c : ℂ) * s) * whG p q s * (s : ℂ) ^ k‖ =
      Real.exp (-(c * s)) * (s ^ p.re * (1 + s) ^ q.re) * s ^ k := by
  rw [norm_mul, norm_mul, norm_whG p q hs, norm_pow, Complex.norm_exp, Complex.norm_real,
    Real.norm_of_nonneg hs.le]
  simp

lemma one_add_pow_le (s : ℝ) (hs : 0 ≤ s) (n : ℕ) : (1 + s) ^ n ≤ 2 ^ n * (1 + s ^ n) := by
  rcases le_total s 1 with h | h
  · calc (1 + s) ^ n ≤ 2 ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
      _ ≤ 2 ^ n * (1 + s ^ n) := by
        have : 0 ≤ s ^ n := pow_nonneg hs n
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) n]
  · calc (1 + s) ^ n ≤ (2 * s) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
      _ = 2 ^ n * s ^ n := by rw [mul_pow]
      _ ≤ 2 ^ n * (1 + s ^ n) := by
        have : (0:ℝ) ≤ 2 ^ n := by positivity
        rw [mul_add, mul_one]; linarith

lemma integrable_whM_aux (p q : ℂ) (hp : -1 < p.re) {c : ℝ} (hc : 0 < c) (k : ℕ) :
    IntegrableOn (fun s : ℝ => Complex.exp (-(c : ℂ) * s) * whG p q s * (s : ℂ) ^ k) (Ioi 0) := by
  set x := p.re with hx
  set y := q.re with hy
  set n := ⌈|y|⌉₊ with hn
  have hmeas : AEStronglyMeasurable (fun s : ℝ => Complex.exp (-(c : ℂ) * s) * whG p q s * (s : ℂ) ^ k)
      (volume.restrict (Ioi 0)) := by
    unfold whG
    exact (by fun_prop : Measurable fun s : ℝ => Complex.exp (-(c : ℂ) * s) * ((s : ℂ) ^ p *
      (1 + (s : ℂ)) ^ q) * (s : ℂ) ^ k).aestronglyMeasurable
  have h1 := integrableOn_rpow_exp_neg' (p := x + k + 1) (r := c) (by have : (0 : ℝ) ≤ k := k.cast_nonneg; linarith) hc
  have h2 := integrableOn_rpow_exp_neg' (p := x + k + n + 1) (r := c)
    (by have : (0 : ℝ) ≤ k := k.cast_nonneg; have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith) hc
  have hB := (h1.add h2).const_mul ((2 : ℝ) ^ n)
  refine Integrable.mono' hB hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs : 0 < s := hs
  rw [norm_whG_integrand p q c k hs]
  have e1 : (1 + s) ^ y ≤ (1 + s) ^ (n : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) ((le_abs_self y).trans (Nat.le_ceil _))
  rw [Real.rpow_natCast] at e1
  have e2 := e1.trans (one_add_pow_le s hs.le n)
  have e3 : s ^ x * s ^ k = s ^ (x + k + 1 - 1) := by
    rw [add_sub_cancel_right, Real.rpow_add hs, Real.rpow_natCast]
  have e4 : s ^ x * s ^ k * s ^ n = s ^ (x + k + n + 1 - 1) := by
    rw [add_sub_cancel_right, Real.rpow_add hs, Real.rpow_add hs, Real.rpow_natCast, Real.rpow_natCast]
  have hE : 0 < Real.exp (-(c * s)) := Real.exp_pos _
  have hsx : 0 < s ^ x := Real.rpow_pos_of_pos hs x
  have hsk : 0 < s ^ k := pow_pos hs k
  calc Real.exp (-(c * s)) * (s ^ x * (1 + s) ^ y) * s ^ k
      = (Real.exp (-(c * s)) * (s ^ x * s ^ k)) * (1 + s) ^ y := by ring
    _ ≤ (Real.exp (-(c * s)) * (s ^ x * s ^ k)) * (2 ^ n * (1 + s ^ n)) :=
        mul_le_mul_of_nonneg_left e2 (by positivity)
    _ = 2 ^ n * (s ^ (x + k + 1 - 1) * Real.exp (-(c * s)) + s ^ (x + k + n + 1 - 1) * Real.exp (-(c * s))) := by
        rw [← e3, ← e4]; ring

lemma integrable_whM (p q : ℂ) (hp : -1 < p.re) {t : ℝ} (ht : 0 < t) (k : ℕ) :
    IntegrableOn (fun s : ℝ => Complex.exp (-(t : ℂ) * s) * whG p q s * (s : ℂ) ^ k) (Ioi 0) :=
  integrable_whM_aux p q hp ht k

lemma hasDerivAt_whM (p q : ℂ) (hp : -1 < p.re) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (whM p q k) (-whM p q (k + 1) t) t := by
  have hint := integrable_whM_aux p q hp (half_pos ht) (k + 1)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun (t : ℝ) (s : ℝ) => Complex.exp (-(t : ℂ) * s) * whG p q s * (s : ℂ) ^ k)
    (F' := fun (t : ℝ) (s : ℝ) => -(Complex.exp (-(t : ℂ) * s) * whG p q s * (s : ℂ) ^ (k + 1)))
    (bound := fun s : ℝ => ‖Complex.exp (-((t / 2 : ℝ) : ℂ) * s) * whG p q s * (s : ℂ) ^ (k + 1)‖)
    (x₀ := t) (s := Metric.ball t (t / 2)) (Metric.ball_mem_nhds t (half_pos ht))
    (Filter.Eventually.of_forall fun x => ?_) ?_ ?_ ?_ hint.norm ?_
  · exact key.2.congr_deriv (by rw [integral_neg]; rfl)
  · -- measurability of F
    unfold whG
    exact (by fun_prop : Measurable fun s : ℝ => Complex.exp (-(x : ℂ) * s) * ((s : ℂ) ^ p *
      (1 + (s : ℂ)) ^ q) * (s : ℂ) ^ k).aestronglyMeasurable
  · exact integrable_whM_aux p q hp ht k
  · unfold whG
    exact (by fun_prop : Measurable fun s : ℝ => -(Complex.exp (-(t : ℂ) * s) * ((s : ℂ) ^ p *
      (1 + (s : ℂ)) ^ q) * (s : ℂ) ^ (k + 1))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs x hx
    have hs : 0 < s := hs
    have hx' : t / 2 < x := by
      have := (Metric.mem_ball.1 hx); rw [Real.dist_eq, abs_lt] at this; linarith
    rw [norm_neg, norm_whG_integrand p q x (k + 1) hs, norm_whG_integrand p q (t / 2) (k + 1) hs]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
    exact Real.exp_le_exp.2 (by nlinarith)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs x hx
    have h1 : HasDerivAt (fun x : ℝ => -(x : ℂ) * (s : ℂ)) (-(s : ℂ)) x := by
      simpa using ((hasDerivAt_id x).ofReal_comp.neg.mul_const (s : ℂ))
    have h2 := ((h1.cexp.mul_const (whG p q s)).mul_const ((s : ℂ) ^ k))
    refine h2.congr_deriv ?_
    ring

lemma contDiffOn_whM (p q : ℂ) (hp : -1 < p.re) (n : ℕ) :
    ∀ k : ℕ, ContDiffOn ℝ n (whM p q k) (Ioi 0) := by
  induction n with
  | zero =>
    intro k
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun t ht => (hasDerivAt_whM p q hp k ht).continuousAt.continuousWithinAt
  | succ n ih =>
    intro k
    rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun t ht => (hasDerivAt_whM p q hp k ht).differentiableAt.differentiableWithinAt,
      fun h => by simp at h, ?_⟩
    exact (ih (k + 1)).neg.congr (fun t ht => (hasDerivAt_whM p q hp k ht).deriv)

/-- The integrand of the integration by parts: `e^{-ts} s^{p+1} (1+s)^{q+1}`. -/
def whP (p q : ℂ) (t s : ℝ) : ℂ :=
  Complex.exp (-(t : ℂ) * s) * (s : ℂ) ^ (p + 1) * (1 + (s : ℂ)) ^ (q + 1)

lemma whP_eq (p q : ℂ) (t : ℝ) {s : ℝ} (hs : 0 < s) :
    whP p q t s = Complex.exp (-(t : ℂ) * s) * whG p q s * (s : ℂ) ^ 1 +
      Complex.exp (-(t : ℂ) * s) * whG p q s * (s : ℂ) ^ 2 := by
  have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have h1s : (1 + (s : ℂ)) ≠ 0 := by exact_mod_cast (by linarith : (1 + s) ≠ 0)
  unfold whP whG
  rw [Complex.cpow_add _ _ hs0, Complex.cpow_add _ _ h1s, Complex.cpow_one, Complex.cpow_one]
  ring

lemma hasDerivAt_whP (p q : ℂ) (hp : -1 < p.re) (t : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (whP p q t)
      (Complex.exp (-(t : ℂ) * s) * whG p q s *
        (-(t : ℂ) * (s : ℂ) * (1 + s) + (p + 1) * (1 + s) + (q + 1) * s)) s := by
  have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have h1s : (1 + (s : ℂ)) ≠ 0 := by exact_mod_cast (by linarith : (1 + s) ≠ 0)
  have hp1 : p + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this; linarith
  have hE : HasDerivAt (fun s : ℝ => -(t : ℂ) * (s : ℂ)) (-(t : ℂ)) s := by
    simpa using ((hasDerivAt_id s).ofReal_comp.const_mul (-(t : ℂ)))
  have hA := hasDerivAt_ofReal_cpow_const hs.ne' hp1
  have hB0 : HasDerivAt (fun z : ℂ => (1 + z) ^ (q + 1)) ((q + 1) * (1 + (s : ℂ)) ^ (q + 1 - 1) * 1) (s : ℂ) :=
    ((hasDerivAt_id (s : ℂ)).const_add 1).cpow_const (by
      left; simp; linarith)
  have hB := hB0.comp_ofReal
  have h := (hE.cexp.mul hA).mul hB
  refine h.congr_deriv ?_
  rw [add_sub_cancel_right, add_sub_cancel_right]
  simp only [Pi.mul_apply]
  have e1 : (s : ℂ) ^ (p + 1) = (s : ℂ) ^ p * s := by rw [Complex.cpow_add _ _ hs0, Complex.cpow_one]
  have e2 : (1 + (s : ℂ)) ^ (q + 1) = (1 + (s : ℂ)) ^ q * (1 + s) := by
    rw [Complex.cpow_add _ _ h1s, Complex.cpow_one]
  unfold whG
  rw [e1, e2]
  ring

lemma moment_rel (p q : ℂ) (hp : -1 < p.re) {t : ℝ} (ht : 0 < t) :
    -(t : ℂ) * whM p q 2 t + (-(t : ℂ) + p + q + 2) * whM p q 1 t + (p + 1) * whM p q 0 t = 0 := by
  have i0 := integrable_whM p q hp ht 0
  have i1 := integrable_whM p q hp ht 1
  have i2 := integrable_whM p q hp ht 2
  have hderiv : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt (whP p q t) ((-(t : ℂ)) *
      (Complex.exp (-(t : ℂ) * s) * whG p q s * (s : ℂ) ^ 2) +
      (-(t : ℂ) + p + q + 2) * (Complex.exp (-(t : ℂ) * s) * whG p q s * (s : ℂ) ^ 1) +
      (p + 1) * (Complex.exp (-(t : ℂ) * s) * whG p q s * (s : ℂ) ^ 0)) s := by
    intro s hs
    refine (hasDerivAt_whP p q hp t hs).congr_deriv ?_
    ring
  have hint : IntegrableOn (fun s : ℝ => (-(t : ℂ)) *
      (Complex.exp (-(t : ℂ) * s) * whG p q s * (s : ℂ) ^ 2) +
      (-(t : ℂ) + p + q + 2) * (Complex.exp (-(t : ℂ) * s) * whG p q s * (s : ℂ) ^ 1) +
      (p + 1) * (Complex.exp (-(t : ℂ) * s) * whG p q s * (s : ℂ) ^ 0)) (Ioi 0) :=
    ((i2.const_mul _).add (i1.const_mul _)).add (i0.const_mul _)
  have hPint : IntegrableOn (whP p q t) (Ioi 0) :=
    (i1.add i2).congr_fun (fun s hs => (whP_eq p q t hs).symm) measurableSet_Ioi
  have hlim : Tendsto (whP p q t) atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi hderiv hint hPint
  have hp1 : p + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this; linarith
  have hcont : ContinuousWithinAt (whP p q t) (Ici 0) 0 := by
    refine ContinuousAt.continuousWithinAt ?_
    unfold whP
    refine ContinuousAt.mul (ContinuousAt.mul (by fun_prop) ?_) ?_
    · exact Complex.continuousAt_ofReal_cpow_const _ _ (Or.inl (by simp; linarith))
    · exact ContinuousAt.cpow (by fun_prop) continuousAt_const (Or.inl (by simp))
  have h0 : whP p q t 0 = 0 := by
    simp [whP, Complex.zero_cpow hp1]
  have := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint hlim
  rw [h0, sub_zero] at this
  rw [integral_add, integral_add, integral_const_mul, integral_const_mul, integral_const_mul] at this
  · simpa [whM] using this
  all_goals first
    | exact (i2.const_mul _).add (i1.const_mul _)
    | exact i0.const_mul _
    | exact i2.const_mul _
    | exact i1.const_mul _

/-- Real powers of `v` are smooth on `(0,∞)`. -/
lemma contDiffOn_ofReal_cpow (σ : ℂ) (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (fun v : ℝ => (v : ℂ) ^ σ) (Ioi 0) := by
  have h : ContDiffOn ℝ n (fun v : ℝ => Complex.exp (σ * ((Real.log v : ℝ) : ℂ))) (Ioi 0) :=
    (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn
      (Real.contDiffOn_log.mono (fun v hv => ne_of_gt hv)))).cexp
  refine h.congr fun v hv => ?_
  have hv0 : (v : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hv)
  rw [Complex.cpow_def_of_ne_zero hv0, ← Complex.ofReal_log (le_of_lt hv)]
  congr 1; ring

/-- `u(v) = v^σ e^{-2πv}`. -/
def whU (σ : ℂ) (v : ℝ) : ℂ := (v : ℂ) ^ σ * Complex.exp (-(2 * Real.pi * (v : ℂ)))

lemma hasDerivAt_whU (σ : ℂ) (hσ : σ ≠ 0) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (whU σ) ((σ / v - 2 * Real.pi) * whU σ v) v := by
  have hv0 : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  have hA := hasDerivAt_ofReal_cpow_const hv.ne' hσ
  have hE : HasDerivAt (fun v : ℝ => -(2 * (Real.pi : ℂ) * (v : ℂ))) (-(2 * (Real.pi : ℂ))) v := by
    simpa using ((hasDerivAt_id v).ofReal_comp.const_mul (-(2 * (Real.pi : ℂ))))
  have h := hA.mul hE.cexp
  refine h.congr_deriv ?_
  rw [Complex.cpow_sub _ _ hv0, Complex.cpow_one]
  unfold whU
  field_simp
  ring

lemma hasDerivAt_whU1 (σ : ℂ) (hσ : σ ≠ 0) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (fun v : ℝ => (σ / v - 2 * Real.pi) * whU σ v)
      ((-σ / (v : ℂ) ^ 2 + (σ / v - 2 * Real.pi) ^ 2) * whU σ v) v := by
  have hv0 : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  have hid : HasDerivAt (fun v : ℝ => (v : ℂ)) 1 v := by simpa using (hasDerivAt_id v).ofReal_comp
  have hi := (hid.inv hv0).const_mul σ |>.sub_const (2 * (Real.pi : ℂ))
  have h := hi.mul (hasDerivAt_whU σ hσ hv)
  refine (h.congr_deriv ?_)
  simp only [Pi.inv_apply]
  field_simp

/-- `G_k(v) = ∫ e^{-4πvs} s^p (1+s)^q s^k ds`. -/
lemma hasDerivAt_whMc (p q : ℂ) (hp : -1 < p.re) (k : ℕ) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (fun v : ℝ => whM p q k (4 * Real.pi * v)) (-(4 * Real.pi : ℂ) * whM p q (k + 1) (4 * Real.pi * v)) v := by
  have ht : 0 < 4 * Real.pi * v := by positivity
  have h := (hasDerivAt_whM p q hp k ht).scomp v ((hasDerivAt_id v).const_mul (4 * Real.pi))
  refine h.congr_deriv ?_
  simp only [Function.comp_def, id, mul_one, Complex.real_smul]
  push_cast; ring

/-- `h(v) = v^σ e^{-2πv} I(4πv)`, the Whittaker function up to a constant. -/
def whH (p q σ : ℂ) (v : ℝ) : ℂ := whU σ v * whM p q 0 (4 * Real.pi * v)

lemma contDiffOn_whH (p q σ : ℂ) (hp : -1 < p.re) (n : ℕ) : ContDiffOn ℝ n (whH p q σ) (Ioi 0) := by
  unfold whH whU
  refine ContDiffOn.mul (ContDiffOn.mul (contDiffOn_ofReal_cpow σ n) ?_) ?_
  · exact (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.contDiffOn)).neg.cexp
  · exact (contDiffOn_whM p q hp n 0).comp (contDiffOn_const.mul contDiffOn_id)
      (fun v hv => by simpa using mul_pos (by positivity : (0 : ℝ) < 4 * Real.pi) hv)

lemma whH_ode (p : ℂ) (hp : -1 < p.re) {v : ℝ} (hv : 0 < v) :
    whOp ((p + 1) / 2 - (p + 1) ^ 2) (whH p (p + 1 / 2) (p + 1)) v = 0 := by
  have hp1 : p + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this; linarith
  set q := p + 1 / 2 with hq
  set σ := p + 1 with hσ
  have hv0 : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  -- first derivative on `(0,∞)`
  have D1 : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (whH p q σ)
      (((σ / x - 2 * Real.pi) * whU σ x) * whM p q 0 (4 * Real.pi * x) +
        whU σ x * (-(4 * Real.pi : ℂ) * whM p q 1 (4 * Real.pi * x))) x := by
    intro x hx
    exact (hasDerivAt_whU σ hp1 hx).mul (hasDerivAt_whMc p q hp 0 hx)
  have D1' : ∀ x ∈ Ioi (0 : ℝ), deriv (whH p q σ) x =
      ((σ / x - 2 * Real.pi) * whU σ x) * whM p q 0 (4 * Real.pi * x) +
        whU σ x * (-(4 * Real.pi : ℂ) * whM p q 1 (4 * Real.pi * x)) := fun x hx => (D1 x hx).deriv
  have D2 : HasDerivAt (fun x : ℝ => ((σ / x - 2 * Real.pi) * whU σ x) * whM p q 0 (4 * Real.pi * x) +
        whU σ x * (-(4 * Real.pi : ℂ) * whM p q 1 (4 * Real.pi * x)))
      (((-σ / (v : ℂ) ^ 2 + (σ / v - 2 * Real.pi) ^ 2) * whU σ v) * whM p q 0 (4 * Real.pi * v) +
        ((σ / v - 2 * Real.pi) * whU σ v) * (-(4 * Real.pi : ℂ) * whM p q 1 (4 * Real.pi * v)) +
        (((σ / v - 2 * Real.pi) * whU σ v) * (-(4 * Real.pi : ℂ) * whM p q 1 (4 * Real.pi * v)) +
          whU σ v * (-(4 * Real.pi : ℂ) * (-(4 * Real.pi : ℂ) * whM p q 2 (4 * Real.pi * v))))) v := by
    refine (((hasDerivAt_whU1 σ hp1 hv).mul (hasDerivAt_whMc p q hp 0 hv)).add
      ((hasDerivAt_whU σ hp1 hv).mul ((hasDerivAt_whMc p q hp 1 hv).const_mul (-(4 * Real.pi : ℂ))))).congr_deriv ?_
    ring
  have hd2 := ((Filter.eventuallyEq_of_mem (Ioi_mem_nhds hv) D1').deriv_eq).trans D2.deriv
  have E := moment_rel p q hp (t := 4 * Real.pi * v) (by positivity)
  unfold whOp
  rw [hd2, D1' v hv]
  simp only [whH]
  push_cast at E
  have hq' : p + q + 2 = 2 * (p + 1) + 1 / 2 := by rw [hq]; ring
  have E' : -(4 * (Real.pi : ℂ) * v) * whM p q 2 (4 * Real.pi * v) +
      (-(4 * (Real.pi : ℂ) * v) + (2 * σ + 1 / 2)) * whM p q 1 (4 * Real.pi * v) +
      σ * whM p q 0 (4 * Real.pi * v) = 0 := by
    rw [hσ]; linear_combination E - whM p q 1 (4 * Real.pi * v) * hq'
  field_simp
  linear_combination (8 * (Real.pi : ℂ) * v * whU σ v) * E'

lemma re_sqrt_nonneg (z : ℂ) : 0 ≤ (Complex.sqrt z).re := by
  by_cases hz : z = 0
  · simp [hz]
  rw [_root_.sqrt_eq_exp hz, Complex.exp_re]
  refine mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc ?_)
  have h1 := Complex.neg_pi_lt_arg z
  have h2 := Complex.arg_le_pi z
  simp only [Complex.div_ofNat_im, Complex.log_im]
  constructor <;> linarith

lemma sqrt_sq' (z : ℂ) : Complex.sqrt z ^ 2 = z := by
  unfold Complex.sqrt
  have := Complex.cpow_nat_inv_pow z (n := 2) (by norm_num)
  simpa using this

lemma whOp_eq_real (c : ℝ) (F : ℝ → ℂ) (v : ℝ) :
    whOp (c : ℂ) F v = ((-v ^ 2 : ℝ) : ℂ) * deriv (deriv F) v + ((4 * Real.pi ^ 2 * v ^ 2 - Real.pi * v : ℝ) : ℂ) * F v -
      ((v / 2 : ℝ) : ℂ) * deriv F v - (c : ℂ) * F v := by
  unfold whOp; push_cast; ring

/-- `whOp` commutes with taking real parts (for real `c`). -/
lemma whOp_re (c : ℝ) {F : ℝ → ℂ} (hF : ContDiffOn ℝ 2 F (Ioi 0)) {v : ℝ} (hv : 0 < v)
    (h : whOp (c : ℂ) F v = 0) : whOp (c : ℂ) (fun v => ((F v).re : ℂ)) v = 0 := by
  set L : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.reCLM with hL
  have hLz : ∀ z, L z = ((z.re : ℝ) : ℂ) := fun z => rfl
  have hF' : (2 : WithTop ℕ∞) = 1 + 1 := by norm_num
  rw [hF', contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi] at hF
  obtain ⟨hdiff, -, hd⟩ := hF
  have hdd : DifferentiableOn ℝ (deriv F) (Ioi 0) := hd.differentiableOn (by norm_num)
  have hFd : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun v => ((F v).re : ℂ)) (L (deriv F x)) x := fun x hx =>
    L.hasFDerivAt.comp_hasDerivAt x
      ((hdiff x hx).differentiableAt (isOpen_Ioi.mem_nhds hx)).hasDerivAt
  have hderiv1 : deriv (fun v => ((F v).re : ℂ)) =ᶠ[𝓝 v] fun x => L (deriv F x) := by
    filter_upwards [Ioi_mem_nhds hv] with x hx using (hFd x hx).deriv
  have hderiv2 : deriv (deriv (fun v => ((F v).re : ℂ))) v = L (deriv (deriv F) v) := by
    rw [hderiv1.deriv_eq]
    exact (L.hasFDerivAt.comp_hasDerivAt v
      ((hdd v hv).differentiableAt (isOpen_Ioi.mem_nhds hv)).hasDerivAt).deriv
  rw [whOp_eq_real] at h
  have hz' : (-v ^ 2) * (deriv (deriv F) v).re + (4 * Real.pi ^ 2 * v ^ 2 - Real.pi * v) * (F v).re -
      (v / 2) * (deriv F v).re - c * (F v).re = 0 := by
    have := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul, Complex.zero_re] at this
    linarith
  rw [whOp_eq_real, hderiv2, (hFd v hv).deriv]
  simp only [hLz]
  exact_mod_cast hz'

lemma whOp_smul (c K : ℂ) {F : ℝ → ℂ} (hF : ContDiffOn ℝ 2 F (Ioi 0)) {v : ℝ} (hv : 0 < v) :
    whOp c (fun v => K * F v) v = K * whOp c F v := by
  have hF' : (2 : WithTop ℕ∞) = 1 + 1 := by norm_num
  rw [hF', contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi] at hF
  obtain ⟨hdiff, -, hd⟩ := hF
  have hdd : DifferentiableOn ℝ (deriv F) (Ioi 0) := hd.differentiableOn (by norm_num)
  have h1 : ∀ x ∈ Ioi (0 : ℝ), deriv (fun v => K * F v) x = K * deriv F x := fun x hx =>
    (((hdiff x hx).differentiableAt (isOpen_Ioi.mem_nhds hx)).hasDerivAt.const_mul K).deriv
  have h2 : deriv (deriv fun v => K * F v) v = K * deriv (deriv F) v := by
    rw [(Filter.eventuallyEq_of_mem (Ioi_mem_nhds hv) h1).deriv_eq]
    exact (((hdd v hv).differentiableAt (isOpen_Ioi.mem_nhds hv)).hasDerivAt.const_mul K).deriv
  unfold whOp
  rw [h1 v hv, h2]
  ring

lemma whOp_congr (c : ℂ) {F G : ℝ → ℂ} {v : ℝ} (hv : 0 < v) (h : ∀ x ∈ Ioi (0 : ℝ), F x = G x) :
    whOp c F v = whOp c G v := by
  have e : F =ᶠ[𝓝 v] G := Filter.eventuallyEq_of_mem (Ioi_mem_nhds hv) h
  unfold whOp
  rw [e.deriv_eq, e.deriv.deriv_eq, e.self_of_nhds]

lemma poly_exp_bound (a : ℝ) : ∃ C : ℝ, ∀ v : ℝ, 1 ≤ v →
    v ^ a * Real.exp (-(2 * Real.pi * v)) ≤ C * Real.exp (-(Real.pi * v)) := by
  set n := ⌈a⌉₊ with hn
  refine ⟨(n.factorial : ℝ) / Real.pi ^ n, fun v hv => ?_⟩
  have hv0 : 0 < v := by linarith
  have h1 : v ^ a ≤ v ^ n := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hv (Nat.le_ceil a)
  have h2 := Real.pow_div_factorial_le_exp (Real.pi * v) (by positivity) n
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have hπ : 0 < Real.pi ^ n := by positivity
  have h3 : v ^ n ≤ (n.factorial : ℝ) / Real.pi ^ n * Real.exp (Real.pi * v) := by
    rw [mul_pow, div_le_iff₀ hfac] at h2
    rw [div_mul_eq_mul_div, le_div_iff₀ hπ]
    nlinarith
  calc v ^ a * Real.exp (-(2 * Real.pi * v))
      ≤ ((n.factorial : ℝ) / Real.pi ^ n * Real.exp (Real.pi * v)) * Real.exp (-(2 * Real.pi * v)) :=
        mul_le_mul_of_nonneg_right (h1.trans h3) (Real.exp_pos _).le
    _ = (n.factorial : ℝ) / Real.pi ^ n * Real.exp (-(Real.pi * v)) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- The complex-valued Whittaker function `v^{-1/4} W_{1/4,μ}(4πv)`. -/
def whF (μ : ℂ) (v : ℝ) : ℂ := (v : ℂ) ^ (-(1 / 4 : ℂ)) * whittakerW (1 / 4) μ (4 * Real.pi * v)

/-- The constant relating `whF` and `whH`. -/
def whK (μ : ℂ) : ℂ := (((4 * Real.pi : ℝ)) : ℂ) ^ (μ + 1 / 2) / Complex.Gamma (μ - 1 / 4 + 1 / 2)

lemma whF_eq (μ : ℂ) {v : ℝ} (hv : 0 < v) :
    whF μ v = whK μ * whH (μ - 1 / 4 - 1 / 2) (μ - 1 / 4 - 1 / 2 + 1 / 2) (μ - 1 / 4 - 1 / 2 + 1) v := by
  have hv0 : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  have hI : (∫ s in Ioi (0 : ℝ), Complex.exp (-((4 * Real.pi * v : ℝ) : ℂ) * s) * (s : ℂ) ^ (μ - 1 / 4 - 1 / 2) *
      (1 + (s : ℂ)) ^ (μ + 1 / 4 - 1 / 2)) =
      whM (μ - 1 / 4 - 1 / 2) (μ - 1 / 4 - 1 / 2 + 1 / 2) 0 (4 * Real.pi * v) := by
    unfold whM whG
    rw [show μ - 1 / 4 - 1 / 2 + 1 / 2 = μ + 1 / 4 - 1 / 2 by ring]
    simp only [pow_zero, mul_one, mul_assoc]
  unfold whF whittakerW
  rw [hI]
  unfold whK whH whU
  have e3 : (v : ℂ) ^ (-(1 / 4 : ℂ)) * (v : ℂ) ^ (μ + 1 / 2) = (v : ℂ) ^ (μ - 1 / 4 - 1 / 2 + 1) := by
    rw [← Complex.cpow_add _ _ hv0]; congr 1; ring
  have e4 : Complex.exp (-((4 * Real.pi * v : ℝ) : ℂ) / 2) = Complex.exp (-(2 * (Real.pi : ℂ) * (v : ℂ))) := by
    congr 1; push_cast; ring
  rw [e4, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by positivity) hv.le]
  push_cast
  linear_combination ((((4 : ℂ) * Real.pi) ^ (μ + 1 / 2) * Complex.exp (-(2 * (Real.pi : ℂ) * (v : ℂ))) /
    Complex.Gamma (μ - 1 / 4 + 1 / 2)) * whM (μ - 1 / 4 - 1 / 2) (μ - 1 / 4 - 1 / 2 + 1 / 2) 0 (4 * Real.pi * v)) * e3

lemma whitIndex_facts (lam : ℝ) :
    0 ≤ (whitIndex lam).re ∧ ((whitIndex lam) - 1 / 4 - 1 / 2 + 1) / 2 - ((whitIndex lam) - 1 / 4 - 1 / 2 + 1) ^ 2
      = (lam : ℂ) / 4 := by
  have hs := sqrt_sq' (1 / 4 - (lam : ℂ))
  refine ⟨?_, ?_⟩
  · unfold whitIndex
    rw [Complex.div_ofNat_re]
    exact div_nonneg (re_sqrt_nonneg _) (by norm_num)
  · unfold whitIndex
    linear_combination (-1 / 4 : ℂ) * hs

theorem Wh_ode (lam : ℝ) :
    ContDiffOn ℝ 2 (fun v => (Wh lam v : ℂ)) (Ioi 0) ∧
      ∀ v : ℝ, 0 < v → whOp ((lam : ℂ) / 4) (fun v => (Wh lam v : ℂ)) v = 0 := by
  obtain ⟨hre, hc⟩ := whitIndex_facts lam
  set μ := whitIndex lam with hμ
  set p := μ - 1 / 4 - 1 / 2 with hpdef
  have hp : -1 < p.re := by
    simp only [hpdef, Complex.sub_re]; norm_num; linarith
  have hWh : ∀ v : ℝ, 0 < v → (Wh lam v : ℂ) = (((whK μ * whH p (p + 1 / 2) (p + 1) v).re : ℝ) : ℂ) := by
    intro v hv
    rw [← whF_eq μ hv]; rfl
  have hsm : ContDiffOn ℝ 2 (fun v => whK μ * whH p (p + 1 / 2) (p + 1) v) (Ioi 0) := by
    have := contDiffOn_const (c := whK μ) |>.mul (contDiffOn_whH p (p + 1 / 2) (p + 1) hp 2)
    simpa using this
  refine ⟨?_, ?_⟩
  · exact (Complex.ofRealCLM.contDiff.comp_contDiffOn
      (Complex.reCLM.contDiff.comp_contDiffOn hsm)).congr (fun v hv => hWh v hv)
  · intro v hv
    have hcR : (lam : ℂ) / 4 = ((lam / 4 : ℝ) : ℂ) := by push_cast; ring
    rw [hcR, whOp_congr _ hv (fun x hx => hWh x hx)]
    refine whOp_re (lam / 4) hsm hv ?_
    have hH : ContDiffOn ℝ 2 (whH p (p + 1 / 2) (p + 1)) (Ioi 0) := by
      simpa using contDiffOn_whH p (p + 1 / 2) (p + 1) hp 2
    rw [← hcR, whOp_smul _ _ hH hv,
      ← hc, whH_ode p hp hv, mul_zero]

lemma exists_norm_whM_le (p q : ℂ) (hp : -1 < p.re) (k : ℕ) {t0 : ℝ} (ht0 : 0 < t0) :
    ∃ B : ℝ, ∀ t : ℝ, t0 ≤ t → ‖whM p q k t‖ ≤ B := by
  have hint := (integrable_whM_aux p q hp ht0 k).norm
  refine ⟨∫ s in Ioi (0 : ℝ), ‖Complex.exp (-(t0 : ℂ) * s) * whG p q s * (s : ℂ) ^ k‖, fun t ht => ?_⟩
  unfold whM
  refine norm_integral_le_of_norm_le hint ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs : 0 < s := hs
  rw [norm_whG_integrand p q t k hs, norm_whG_integrand p q t0 k hs]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
  exact Real.exp_le_exp.2 (by nlinarith)

lemma hasDerivAt_whH (p q σ : ℂ) (hp : -1 < p.re) (hσ : σ ≠ 0) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (whH p q σ)
      (((σ / v - 2 * Real.pi) * whU σ v) * whM p q 0 (4 * Real.pi * v) +
        whU σ v * (-(4 * Real.pi : ℂ) * whM p q 1 (4 * Real.pi * v))) v :=
  (hasDerivAt_whU σ hσ hv).mul (hasDerivAt_whMc p q hp 0 hv)

lemma norm_whU (σ : ℂ) {v : ℝ} (hv : 0 < v) :
    ‖whU σ v‖ = v ^ σ.re * Real.exp (-(2 * Real.pi * v)) := by
  unfold whU
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hv, Complex.norm_exp]
  congr 2
  simp

/-- **(leaf)** `Wh` and `Wh'` decay exponentially (`W_{κ,μ}(t) ~ t^κ e^{−t/2}`, `t = 4πv`: rate `e^{−2πv}`). -/
theorem Wh_decay (lam : ℝ) : ∃ C : ℝ, ∀ v : ℝ, 1 ≤ v →
    ‖(Wh lam v : ℂ)‖ ≤ C * Real.exp (-Real.pi * v) ∧
      ‖deriv (fun v => (Wh lam v : ℂ)) v‖ ≤ C * Real.exp (-Real.pi * v) := by
  obtain ⟨hre, hc⟩ := whitIndex_facts lam
  set μ := whitIndex lam with hμ
  set p := μ - 1 / 4 - 1 / 2 with hpdef
  have hp : -1 < p.re := by
    simp only [hpdef, Complex.sub_re]; norm_num; linarith
  have hσ : p + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this; linarith
  set σ := p + 1 with hσdef
  obtain ⟨B0, hB0⟩ := exists_norm_whM_le p (p + 1 / 2) hp 0 (by positivity : (0 : ℝ) < 4 * Real.pi)
  obtain ⟨B1, hB1⟩ := exists_norm_whM_le p (p + 1 / 2) hp 1 (by positivity : (0 : ℝ) < 4 * Real.pi)
  obtain ⟨Cp, hCp⟩ := poly_exp_bound σ.re
  have hWh : ∀ v : ℝ, 0 < v → (Wh lam v : ℂ) = (((whK μ * whH p (p + 1 / 2) σ v).re : ℝ) : ℂ) := by
    intro v hv
    rw [← whF_eq μ hv]; rfl
  refine ⟨‖whK μ‖ * (Cp * ((‖σ‖ + 2 * Real.pi) * B0 + 4 * Real.pi * B1 + B0)), fun v hv => ?_⟩
  have hv0 : 0 < v := by linarith
  have ht : 4 * Real.pi ≤ 4 * Real.pi * v := by nlinarith [Real.pi_pos]
  have hb0 := hB0 _ ht
  have hb1 := hB1 _ ht
  have hB0n : 0 ≤ B0 := (norm_nonneg _).trans hb0
  have hB1n : 0 ≤ B1 := (norm_nonneg _).trans hb1
  have hu := norm_whU σ hv0
  have hCpv := hCp v hv
  have hepos : 0 < Real.exp (-Real.pi * v) := Real.exp_pos _
  have hU0 : 0 ≤ ‖whU σ v‖ := norm_nonneg _
  have hUle : ‖whU σ v‖ ≤ Cp * Real.exp (-Real.pi * v) := by
    rw [hu]; rw [neg_mul]; exact hCpv
  have hCpn : 0 ≤ Cp * Real.exp (-Real.pi * v) := hU0.trans hUle
  have hK0 : 0 ≤ ‖whK μ‖ := norm_nonneg _
  have hL : ∀ z : ℂ, ‖((z.re : ℝ) : ℂ)‖ ≤ ‖z‖ := fun z => by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact Complex.abs_re_le_norm z
  have hsig : ‖(σ / v - 2 * Real.pi : ℂ)‖ ≤ ‖σ‖ + 2 * Real.pi := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hv0.le, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    simp only [Complex.norm_ofNat]
    have : ‖σ‖ / v ≤ ‖σ‖ := div_le_self (norm_nonneg _) hv
    linarith
  constructor
  · rw [hWh v hv0]
    refine (hL _).trans ?_
    rw [norm_mul]
    unfold whH
    rw [norm_mul]
    calc ‖whK μ‖ * (‖whU σ v‖ * ‖whM p (p + 1 / 2) 0 (4 * Real.pi * v)‖)
        ≤ ‖whK μ‖ * ((Cp * Real.exp (-Real.pi * v)) * B0) := by gcongr
      _ ≤ _ := by
        have : 0 ≤ (‖σ‖ + 2 * Real.pi) * B0 + 4 * Real.pi * B1 := by positivity
        nlinarith [mul_nonneg hK0 (mul_nonneg hCpn hB0n), mul_nonneg hK0 (mul_nonneg hCpn this)]
  · have hev : (fun v => (Wh lam v : ℂ)) =ᶠ[𝓝 v]
        fun x => ((Complex.reCLM (whK μ * whH p (p + 1 / 2) σ x) : ℝ) : ℂ) := by
      filter_upwards [Ioi_mem_nhds hv0] with x hx using hWh x hx
    have hD : HasDerivAt (fun x => (((Complex.reCLM (whK μ * whH p (p + 1 / 2) σ x)) : ℝ) : ℂ))
        ((((whK μ * (((σ / v - 2 * Real.pi) * whU σ v) * whM p (p + 1 / 2) 0 (4 * Real.pi * v) +
        whU σ v * (-(4 * Real.pi : ℂ) * whM p (p + 1 / 2) 1 (4 * Real.pi * v)))).re : ℝ)) : ℂ) v := by
      have := (Complex.ofRealCLM.comp Complex.reCLM).hasFDerivAt.comp_hasDerivAt v
        ((hasDerivAt_whH p (p + 1 / 2) σ hp hσ hv0).const_mul (whK μ))
      exact this
    rw [hev.deriv_eq, hD.deriv]
    refine (hL _).trans ?_
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hK0).trans ?_
    rw [norm_mul, norm_mul, norm_mul, norm_mul]
    have h4 : ‖(-(4 * Real.pi : ℂ))‖ = 4 * Real.pi := by
      rw [norm_neg, norm_mul, Complex.norm_real]; simp [Real.pi_pos.le]
    rw [h4]
    have h1 : ‖(σ / v - 2 * Real.pi : ℂ)‖ * ‖whU σ v‖ * ‖whM p (p + 1 / 2) 0 (4 * Real.pi * v)‖ ≤
        (‖σ‖ + 2 * Real.pi) * (Cp * Real.exp (-Real.pi * v)) * B0 := by gcongr
    have h2 : ‖whU σ v‖ * (4 * Real.pi * ‖whM p (p + 1 / 2) 1 (4 * Real.pi * v)‖) ≤
        (Cp * Real.exp (-Real.pi * v)) * (4 * Real.pi * B1) := by gcongr
    have h3 : 0 ≤ ‖whK μ‖ * (Cp * Real.exp (-Real.pi * v)) * B0 :=
      mul_nonneg (mul_nonneg hK0 hCpn) hB0n
    calc ‖whK μ‖ * (‖(σ / v - 2 * Real.pi : ℂ)‖ * ‖whU σ v‖ * ‖whM p (p + 1 / 2) 0 (4 * Real.pi * v)‖ +
          ‖whU σ v‖ * (4 * Real.pi * ‖whM p (p + 1 / 2) 1 (4 * Real.pi * v)‖))
        ≤ ‖whK μ‖ * ((‖σ‖ + 2 * Real.pi) * (Cp * Real.exp (-Real.pi * v)) * B0 +
          (Cp * Real.exp (-Real.pi * v)) * (4 * Real.pi * B1)) := by gcongr
      _ ≤ _ := by nlinarith

end DirichletWeylBound.POS.Unit.Xi
