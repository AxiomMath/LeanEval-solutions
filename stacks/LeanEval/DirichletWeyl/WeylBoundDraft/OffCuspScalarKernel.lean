module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.OffCuspScalarKernel
open Real MeasureTheory
open scoped ComplexConjugate

/-- The literal imaginary coordinate determined by a nonzero bottom-left entry. -/
@[expose] def height (c d x r : ℝ) : ℝ := exp r / ((c*x+d)^2+(c*exp r)^2)

/-- The reflected logarithmic height after the horizontal affine substitution. -/
@[expose] def reflected (c r u : ℝ) : ℝ := -r-2*log |c|-log (1+u^2)

lemma one_add_sq_pos (u : ℝ) : 0 < 1+u^2 := by positivity

lemma height_pos {c : ℝ} (hc : c ≠ 0) (d x r : ℝ) : 0 < height c d x r := by
  unfold height
  exact div_pos (exp_pos r) (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (mul_ne_zero hc (exp_ne_zero r))))

lemma height_affine {c : ℝ} (hc : c ≠ 0) (d r u : ℝ) :
    height c d (exp r*u-d/c) r = exp (-r)/(c^2*(1+u^2)) := by
  have he := exp_ne_zero r
  have hu : 1+u^2 ≠ 0 := (one_add_sq_pos u).ne'
  unfold height
  rw [exp_neg]
  have h : c*(exp r*u-d/c)+d=c*exp r*u := by field_simp; ring
  rw [h]
  field_simp
  ring

lemma exp_reflected {c : ℝ} (hc : c ≠ 0) (r u : ℝ) :
    exp (reflected c r u)=exp (-r)/(c^2*(1+u^2)) := by
  have ha : 0 < |c| := abs_pos.mpr hc
  rw [reflected, exp_sub, exp_sub, show 2*log |c| = log |c|+log |c| by ring, exp_add, exp_log ha, exp_log (one_add_sq_pos u)]
  rw [← pow_two, sq_abs, div_div]

lemma log_height_affine {c : ℝ} (hc : c ≠ 0) (d r u : ℝ) :
    log (height c d (exp r*u-d/c) r)=reflected c r u := by
  rw [height_affine hc, ← exp_reflected hc, log_exp]

/-- The Jacobian and both logarithmic half-densities cancel the observation height. -/
lemma half_density {c : ℝ} (hc : c ≠ 0) (r u : ℝ) :
    exp r * exp (-r/2) * exp (reflected c r u/2) =
      |c|⁻¹ * exp (-log (1+u^2)/2) := by
  rw [← exp_add, ← exp_add]
  have ha : 0 < |c| := abs_pos.mpr hc
  rw [show r+-r/2+reflected c r u/2 = -log |c| + -log (1+u^2)/2 by unfold reflected; ring,
    exp_add, exp_neg, exp_log ha]

/-- The scalar off-cusp kernel after affine change of variables. -/
@[expose] def kernel (g : ℝ → ℂ) (c r : ℝ) : ℂ :=
  (|c|⁻¹ : ℝ) * ∫ u : ℝ, (exp (-log (1+u^2)/2):ℂ) * conj (g (reflected c r u))

lemma weight_eq_sqrt (u : ℝ) :
    exp (-log (1+u^2)/2)=(Real.sqrt (1+u^2))⁻¹ := by
  rw [neg_div, exp_neg, exp_half, exp_log (one_add_sq_pos u)]

/-- The original uncut full-line half-density integral for an actual bottom row. -/
@[expose] def fullLine (g : ℝ → ℂ) (c d r : ℝ) : ℂ :=
  (exp (-r/2):ℂ) * ∫ x : ℝ, (exp (log (height c d x r)/2):ℂ) *
    conj (g (log (height c d x r)))

lemma affine_integral (F : ℝ → ℂ) (r v : ℝ) :
    (exp r:ℂ) * (∫ u : ℝ, F (exp r*u+v)) = ∫ x : ℝ, F x := by
  rw [Measure.integral_comp_mul_left (fun x => F (x+v)) (exp r),
    integral_add_right_eq_self, abs_of_pos (inv_pos.mpr (exp_pos r)),
    Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (exp_ne_zero r),
    Complex.ofReal_one, one_mul]

/-- Exact Jacobian-normalized full-line identity, independent of the horizontal shift. -/
theorem fullLine_eq_kernel (g : ℝ → ℂ) {c : ℝ} (hc : c ≠ 0) (d r : ℝ) :
    fullLine g c d r = kernel g c r := by
  unfold fullLine
  rw [← affine_integral (fun x => (exp (log (height c d x r)/2):ℂ) *
      conj (g (log (height c d x r)))) r (-d/c)]
  rw [← mul_assoc, ← integral_const_mul]
  unfold kernel
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with u
  rw [show exp r*u+(-d/c)=exp r*u-d/c by ring, log_height_affine hc]
  have h := congrArg (fun x : ℝ => (x:ℂ)) (half_density hc r u)
  simp only [Complex.ofReal_mul, Complex.ofReal_inv] at h
  calc
    _ = ((exp r:ℂ)*(exp (-r/2):ℂ)*(exp (reflected c r u/2):ℂ))*
        conj (g (reflected c r u)) := by ring
    _ = _ := by rw [h, Complex.ofReal_inv]; ring

lemma compact_integrand (g : ℝ → ℂ) {a b : ℝ}
    (hs : Function.support g ⊆ Set.Icc a b) (c r : ℝ) :
    HasCompactSupport (fun u : ℝ => (exp (-log (1+u^2)/2):ℂ) * conj (g (reflected c r u))) := by
  let A := -r-2*log |c|-a
  let R := exp A+1
  apply HasCompactSupport.intro (isCompact_Icc : IsCompact (Set.Icc (-R) R))
  intro u hu
  have hu' : R < |u| := by
    simp only [Set.mem_Icc, not_and_or, not_le] at hu
    rcases hu with hu | hu
    · exact lt_abs.mpr (Or.inr (by linarith))
    · exact lt_abs.mpr (Or.inl hu)
  have he : exp A < 1+u^2 := by
    have hpos := exp_pos A
    have hsquare := sq_abs u
    dsimp [R] at hu'
    nlinarith [sq_nonneg (|u|-1)]
  have hl : A < log (1+u^2) := by
    simpa only [log_exp] using log_lt_log (exp_pos A) he
  have hga : reflected c r u < a := by dsimp [reflected,A] at *; linarith
  have hz : g (reflected c r u)=0 := by
    by_contra hn
    exact (not_le_of_gt hga) (hs hn).1
  simp only [hz,map_zero,mul_zero]

lemma integrable_integrand (g : ℝ → ℂ) (hg : Continuous g) {a b : ℝ}
    (hs : Function.support g ⊆ Set.Icc a b) (c r : ℝ) :
    Integrable (fun u : ℝ => (exp (-log (1+u^2)/2):ℂ) * conj (g (reflected c r u))) := by
  apply Continuous.integrable_of_hasCompactSupport ?_ (compact_integrand g hs c r)
  have hl : Continuous (fun u : ℝ => log (1+u^2)) :=
    (continuous_const.add (continuous_id.pow 2)).log
      (fun u => (one_add_sq_pos u).ne')
  have hr : Continuous (fun u : ℝ => reflected c r u) := continuous_const.sub hl
  exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (hl.neg.div_const 2))).mul
    (Complex.continuous_conj.comp (hg.comp hr))

lemma exp_half_reflected {c : ℝ} (hc : c ≠ 0) (r u : ℝ) :
    exp (reflected c r u/2) = (exp (-r/2)*|c|⁻¹)*exp (-log (1+u^2)/2) := by
  rw [show reflected c r u/2 = (-r/2 + -log |c|) + -log (1+u^2)/2 by unfold reflected; ring,
    exp_add, exp_add, exp_neg (log |c|), exp_log (abs_pos.mpr hc)]

lemma integrable_fullLine (g : ℝ → ℂ) (hg : Continuous g) {a b : ℝ}
    (hs : Function.support g ⊆ Set.Icc a b) {c : ℝ} (hc : c ≠ 0) (d r : ℝ) :
    Integrable (fun x : ℝ => (exp (log (height c d x r)/2):ℂ) *
      conj (g (log (height c d x r)))) := by
  let F := fun x : ℝ => (exp (log (height c d x r)/2):ℂ) * conj (g (log (height c d x r)))
  have haff : Integrable (fun u : ℝ => F (exp r*u-d/c)) := by
    apply ((integrable_integrand g hg hs c r).const_mul ((exp (-r/2)*|c|⁻¹:ℝ):ℂ)).congr
    filter_upwards [] with u
    dsimp [F]
    rw [log_height_affine hc,exp_half_reflected hc]
    simp only [Complex.ofReal_mul]
    ring
  have hh : Integrable (fun x : ℝ => F (x-d/c)) :=
    (integrable_comp_mul_left_iff (fun x : ℝ => F (x-d/c)) (exp_ne_zero r)).mp haff
  simpa only [sub_add_cancel,add_sub_cancel_right] using hh.comp_add_right (d/c)

/-- Reflection sign: translating the input right translates the output left. -/
lemma kernel_translate (g : ℝ → ℂ) (c r τ : ℝ) :
    kernel (fun s => g (s-τ)) c r = kernel g c (r+τ) := by
  unfold kernel
  congr 1
  apply integral_congr_ae
  filter_upwards [] with u
  rw [show reflected c r u-τ=reflected c (r+τ) u by unfold reflected; ring]

end DirichletWeylBound.OffCuspScalarKernel
