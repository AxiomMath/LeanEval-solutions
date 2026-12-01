module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

set_option maxSynthPendingDepth 3

/-!
# Euler ODE solutions asymptotic to an affine function vanish

A solution of `y² c'' + λ c = 0` (`λ ≠ 0`) on `(Y, ∞)` with `c = α + β y + O(e^{-κ y})` has `α = β = 0`.

Proof: with `s(1-s) = λ` and `u_s(y) = exp (s log y)`, the Wronskian `c u_s' - c' u_s` is constant.
Choosing `Re s ≥ 1/2`, the estimate `c' = β + O(1/y)` forces `β = 0`; then the Wronskian for `1 - s`
tends to `0`, so vanishes, so `y c' = (1-s) c`, and `c' = O(y⁻²)` forces `α = 0`.
-/

@[expose] public section
open Filter Topology

noncomputable section
namespace DirichletWeylBound.POS

namespace EulerODEAffine

variable {c : ℝ → ℂ} {lam : ℂ} {Y : ℝ}

lemma diff_aux (hd : ContDiffOn ℝ 2 c (Set.Ioi Y)) :
    (∀ y : ℝ, Y < y → DifferentiableAt ℝ c y) ∧
      (∀ y : ℝ, Y < y → DifferentiableAt ℝ (deriv c) y) := by
  have h2 : ContDiffOn ℝ (1 + 1) c (Set.Ioi Y) := by
    have : (2 : WithTop ℕ∞) = 1 + 1 := by norm_num
    rwa [← this]
  rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi] at h2
  obtain ⟨h1, -, h3⟩ := h2
  have h3' : DifferentiableOn ℝ (deriv c) (Set.Ioi Y) := h3.differentiableOn (by simp)
  exact ⟨fun y hy => h1.differentiableAt (isOpen_Ioi.mem_nhds hy),
    fun y hy => h3'.differentiableAt (isOpen_Ioi.mem_nhds hy)⟩

lemma hasDerivAt_ofReal_id (x : ℝ) : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x :=
  (Complex.ofRealCLM.hasDerivAt (x := x)).congr_deriv (by simp)

/-- One-step estimate for `c'`. -/
lemma deriv_est (hd : ContDiffOn ℝ 2 c (Set.Ioi Y)) (hY : 0 ≤ Y)
    (hode : ∀ y : ℝ, Y < y → (y : ℂ) ^ 2 * deriv (deriv c) y + lam * c y = 0)
    {y : ℝ} (hy : Y < y) {B ρ : ℝ} {β : ℂ}
    (hB : ∀ x ∈ Set.Icc y (y + 1), ‖c x‖ ≤ B)
    (hρ : ‖c (y + 1) - c y - β‖ ≤ ρ) :
    ‖deriv c y - β‖ ≤ ρ + ‖lam‖ * B / y ^ 2 := by
  obtain ⟨da, dda⟩ := diff_aux hd
  have hy0 : 0 < y := lt_of_le_of_lt hY hy
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB y ⟨le_rfl, by linarith⟩)
  set M := ‖lam‖ * B / y ^ 2 with hMdef
  have hM0 : 0 ≤ M := by positivity
  have hM : ∀ x ∈ Set.Icc y (y + 1), ‖deriv (deriv c) x‖ ≤ M := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le hy0 hx.1
    have h := hode x (lt_of_lt_of_le hy hx.1)
    have hx2 : ((x : ℂ) ^ 2) ≠ 0 := by
      have : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
      exact pow_ne_zero 2 this
    have e : deriv (deriv c) x = -(lam * c x) / (x : ℂ) ^ 2 := by
      rw [eq_div_iff hx2]; linear_combination h
    rw [e, norm_div, norm_neg, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hx0]
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (hB x hx) (norm_nonneg _))
      (by positivity) (pow_le_pow_left₀ hy0.le hx.1 2)
  have hconv : Convex ℝ (Set.Icc y (y + 1)) := convex_Icc _ _
  have step1 : ∀ x ∈ Set.Icc y (y + 1), ‖deriv c x - deriv c y‖ ≤ M * ‖x - y‖ := by
    intro x hx
    exact hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := deriv c) (f' := deriv (deriv c)) (C := M)
      (fun z hz => (dda z (lt_of_lt_of_le hy hz.1)).hasDerivAt.hasDerivWithinAt) hM
      ⟨le_rfl, by linarith⟩ hx
  set f : ℝ → ℂ := fun x => c x - ((x : ℂ) - y) * deriv c y with hf
  have hfd : ∀ x ∈ Set.Icc y (y + 1),
      HasDerivWithinAt f (deriv c x - deriv c y) (Set.Icc y (y + 1)) x := by
    intro x hx
    have h1 := (da x (lt_of_lt_of_le hy hx.1)).hasDerivAt
    have h2 := (((hasDerivAt_ofReal_id x).sub_const (y : ℂ)).mul_const (deriv c y))
    have := h1.sub h2
    simp only [one_mul] at this
    exact this.hasDerivWithinAt
  have hfb : ∀ x ∈ Set.Icc y (y + 1), ‖deriv c x - deriv c y‖ ≤ M := by
    intro x hx
    refine (step1 x hx).trans ?_
    have : ‖x - y‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hx.1, hx.2]
    nlinarith
  have step2 := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hfd hfb
    (x := y) (y := y + 1) ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
  have hfy : f y = c y := by simp [hf]
  have hfy1 : f (y + 1) = c (y + 1) - deriv c y := by simp [hf]
  rw [hfy, hfy1] at step2
  have e2 : ‖y + 1 - y‖ = 1 := by simp
  rw [e2, mul_one] at step2
  have : deriv c y - β = (c (y + 1) - c y - β) - (c (y + 1) - deriv c y - c y) := by ring
  rw [this]
  calc _ ≤ ‖c (y + 1) - c y - β‖ + ‖c (y + 1) - deriv c y - c y‖ := norm_sub_le _ _
    _ ≤ ρ + M := add_le_add hρ step2

/-- The power function `y ↦ y ^ s = exp (s log y)` on `y > 0`. -/
def pw (s : ℂ) (y : ℝ) : ℂ := Complex.exp (s * (Real.log y : ℂ))

lemma norm_pw (s : ℂ) (y : ℝ) : ‖pw s y‖ = Real.exp (s.re * Real.log y) := by
  simp [pw, Complex.norm_exp]

lemma pw_ne_zero (s : ℂ) (y : ℝ) : pw s y ≠ 0 := Complex.exp_ne_zero _

lemma pw_hasDerivAt (s : ℂ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (pw s) (pw s y * (s / y)) y := by
  have h1 : HasDerivAt (fun t : ℝ => (Real.log t : ℂ)) ((y⁻¹ : ℝ) : ℂ) y :=
    (Real.hasDerivAt_log hy.ne').ofReal_comp
  have h2 := HasDerivAt.cexp (HasDerivAt.const_mul s h1)
  refine h2.congr_deriv ?_
  simp [pw, div_eq_mul_inv]

/-- The Wronskian `c u_s' - c' u_s` with `u_s = y ^ s`. -/
def wr (s : ℂ) (c : ℝ → ℂ) (y : ℝ) : ℂ := pw s y * (s * c y / y - deriv c y)

lemma wr_const (hd : ContDiffOn ℝ 2 c (Set.Ioi Y)) (hY : 0 ≤ Y)
    (hode : ∀ y : ℝ, Y < y → (y : ℂ) ^ 2 * deriv (deriv c) y + lam * c y = 0)
    {s : ℂ} (hs : s * (1 - s) = lam) {x z : ℝ} (hx : Y < x) (hz : Y < z) :
    wr s c x = wr s c z := by
  obtain ⟨da, dda⟩ := diff_aux hd
  have hder : ∀ y : ℝ, Y < y → HasDerivAt (wr s c) 0 y := by
    intro y hy
    have hy0 : 0 < y := lt_of_le_of_lt hY hy
    have hyc : (y : ℂ) ≠ 0 := by exact_mod_cast hy0.ne'
    have hc := (da y hy).hasDerivAt
    have hc' := (dda y hy).hasDerivAt
    have hq := HasDerivAt.sub (HasDerivAt.div (HasDerivAt.const_mul s hc) (hasDerivAt_ofReal_id y) hyc) hc'
    have := (pw_hasDerivAt s hy0).mul hq
    refine this.congr_deriv ?_
    have h := hode y hy
    have e : deriv (deriv c) y = -(lam * c y) / (y : ℂ) ^ 2 := by
      rw [eq_div_iff (pow_ne_zero 2 hyc)]; linear_combination h
    rw [e, ← hs]
    simp only [Pi.sub_apply, Pi.div_apply]
    field_simp
    ring
  have hopen : IsOpen (Set.Ioi Y) := isOpen_Ioi
  have hdiff : DifferentiableOn ℝ (wr s c) (Set.Ioi Y) :=
    fun y hy => (hder y hy).differentiableAt.differentiableWithinAt
  exact hopen.is_const_of_deriv_eq_zero (convex_Ioi Y).isPreconnected hdiff
    (fun y hy => (hder y hy).deriv) hx hz

lemma exp_le_aux {κ y : ℝ} (hκ : 0 < κ) (hy : 0 < y) :
    Real.exp (-κ * y) ≤ 2 / (κ ^ 2 * y ^ 2) := by
  have h := Real.quadratic_le_exp_of_nonneg (x := κ * y) (by positivity)
  rw [show -κ * y = -(κ * y) by ring, Real.exp_neg, inv_eq_one_div,
    div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  nlinarith [sq_nonneg (κ * y), mul_pos hκ hy]

lemma le_zero_of_bound {Y x a b : ℝ} (h : ∀ y : ℝ, Y < y → x ≤ a / y + b * y ^ (-(1 / 2 : ℝ))) :
    x ≤ 0 := by
  have h1 : Tendsto (fun y : ℝ => a / y + b * y ^ (-(1 / 2 : ℝ))) atTop (𝓝 (0 + b * 0)) :=
    (tendsto_const_nhds.div_atTop tendsto_id).add
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul b)
  simp only [mul_zero, add_zero] at h1
  exact ge_of_tendsto h1 ((eventually_gt_atTop Y).mono h)

lemma exp1_aux {D e : ℝ} (hD : 0 ≤ D) (h : e ≤ 1) : D * e ≤ D := by
  nlinarith

/-- Core statement, for `Y ≥ 1`. -/
lemma core (hd : ContDiffOn ℝ 2 c (Set.Ioi Y)) (hY : 1 ≤ Y)
    (hode : ∀ y : ℝ, Y < y → (y : ℂ) ^ 2 * deriv (deriv c) y + lam * c y = 0)
    (hlam : lam ≠ 0) {α β : ℂ} {D κ : ℝ} (hκ : 0 < κ)
    (hbd : ∀ y : ℝ, Y ≤ y → ‖c y - α - (y : ℂ) * β‖ ≤ D * Real.exp (-κ * y)) :
    α = 0 ∧ β = 0 := by
  have hY0 : 0 ≤ Y := by linarith
  have hD : 0 ≤ D := by
    have h := hbd Y le_rfl
    by_contra h'
    push Not at h'
    have : D * Real.exp (-κ * Y) < 0 := mul_neg_of_neg_of_pos h' (Real.exp_pos _)
    linarith [norm_nonneg (c Y - α - (Y : ℂ) * β)]
  have hexp1 : ∀ x : ℝ, 0 ≤ x → Real.exp (-κ * x) ≤ 1 := fun x hx =>
    Real.exp_le_one_iff.mpr (by nlinarith)
  -- estimate on `c'`
  have hest : ∀ y : ℝ, Y < y → ‖deriv c y - β‖ ≤
      4 * D / (κ ^ 2 * y ^ 2) + ‖lam‖ * (‖α‖ + ‖β‖ * (y + 1) + D) / y ^ 2 := by
    intro y hy
    have hy0 : 0 < y := by linarith
    refine deriv_est hd hY0 hode hy (B := ‖α‖ + ‖β‖ * (y + 1) + D) (β := β) ?_ ?_
    · intro x hx
      have h := hbd x (by linarith [hx.1])
      have hx0 : 0 ≤ x := by linarith [hx.1]
      have h1 := exp1_aux hD (hexp1 x hx0)
      have : ‖c x‖ ≤ ‖c x - α - (x : ℂ) * β‖ + ‖α‖ + ‖(x : ℂ) * β‖ := by
        calc ‖c x‖ = ‖(c x - α - (x : ℂ) * β) + α + (x : ℂ) * β‖ := by congr 1; ring
          _ ≤ ‖(c x - α - (x : ℂ) * β) + α‖ + ‖(x : ℂ) * β‖ := norm_add_le _ _
          _ ≤ ‖c x - α - (x : ℂ) * β‖ + ‖α‖ + ‖(x : ℂ) * β‖ := by
              gcongr; exact norm_add_le _ _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0] at this
      nlinarith [norm_nonneg β, hx.2]
    · have e : c (y + 1) - c y - β = (c (y + 1) - α - ((y + 1 : ℝ) : ℂ) * β) -
          (c y - α - (y : ℂ) * β) := by push_cast; ring
      rw [e]
      have h1 := hbd (y + 1) (by linarith)
      have h2 := hbd y hy.le
      have e1 : Real.exp (-κ * (y + 1)) ≤ Real.exp (-κ * y) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have e2 := exp_le_aux hκ hy0
      calc _ ≤ ‖c (y + 1) - α - ((y + 1 : ℝ) : ℂ) * β‖ + ‖c y - α - (y : ℂ) * β‖ :=
            norm_sub_le _ _
        _ ≤ D * (2 / (κ ^ 2 * y ^ 2)) + D * (2 / (κ ^ 2 * y ^ 2)) := by
            gcongr
            · exact h1.trans (mul_le_mul_of_nonneg_left (e1.trans e2) hD)
            · exact h2.trans (mul_le_mul_of_nonneg_left e2 hD)
        _ = 4 * D / (κ ^ 2 * y ^ 2) := by ring
  set G1 : ℝ := 4 * D / κ ^ 2 + ‖lam‖ * (‖α‖ + D + 2 * ‖β‖) with hG1
  have hest' : ∀ y : ℝ, Y < y → ‖deriv c y - β‖ ≤ G1 / y := by
    intro y hy
    have hy1 : 1 < y := by linarith
    have hy0 : 0 < y := by linarith
    refine (hest y hy).trans ?_
    have h1 : 4 * D / (κ ^ 2 * y ^ 2) ≤ (4 * D / κ ^ 2) / y := by
      rw [← div_div]
      apply div_le_div_of_nonneg_left (by positivity) hy0 (by nlinarith)
    have h2 : ‖lam‖ * (‖α‖ + ‖β‖ * (y + 1) + D) / y ^ 2 ≤ ‖lam‖ * (‖α‖ + D + 2 * ‖β‖) / y := by
      have hB : ‖α‖ + ‖β‖ * (y + 1) + D ≤ (‖α‖ + D + 2 * ‖β‖) * y := by
        nlinarith [norm_nonneg α, norm_nonneg β]
      calc _ ≤ ‖lam‖ * ((‖α‖ + D + 2 * ‖β‖) * y) / y ^ 2 := by
            gcongr
        _ = _ := by field_simp
    rw [hG1, add_div]
    exact add_le_add h1 h2
  have hq : ∀ r : ℂ, ∀ y : ℝ, Y < y →
      ‖(r * c y / y - deriv c y) - (r - 1) * β‖ ≤ (‖r‖ * (‖α‖ + D) + G1) / y := by
    intro r y hy
    have hy0 : 0 < y := by linarith
    have hyc : (y : ℂ) ≠ 0 := by exact_mod_cast hy0.ne'
    have e : (r * c y / y - deriv c y) - (r - 1) * β =
        r * (c y - (y : ℂ) * β) / y - (deriv c y - β) := by field_simp; ring
    rw [e]
    have hcy : ‖c y - (y : ℂ) * β‖ ≤ ‖α‖ + D := by
      have h := hbd y hy.le
      have h1 := exp1_aux hD (hexp1 y hy0.le)
      calc ‖c y - (y : ℂ) * β‖ = ‖(c y - α - (y : ℂ) * β) + α‖ := by congr 1; ring
        _ ≤ ‖c y - α - (y : ℂ) * β‖ + ‖α‖ := norm_add_le _ _
        _ ≤ _ := by linarith
    calc _ ≤ ‖r * (c y - (y : ℂ) * β) / y‖ + ‖deriv c y - β‖ := norm_sub_le _ _
      _ ≤ ‖r‖ * (‖α‖ + D) / y + G1 / y := by
          gcongr
          · rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy0]
            gcongr
          · exact hest' y hy
      _ = _ := by ring
  -- a root
  obtain ⟨s, hs, hsre⟩ : ∃ s : ℂ, s * (1 - s) = lam ∧ 1 / 2 ≤ s.re := by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_eq_mul_self ((-1 : ℂ) ^ 2 - 4 * 1 * lam)
    obtain ⟨x, hx⟩ := exists_quadratic_eq_zero (a := (1 : ℂ)) (b := -1) (c := lam)
      one_ne_zero ⟨z, by rw [discrim]; exact hz⟩
    by_cases h : 1 / 2 ≤ x.re
    · exact ⟨x, by linear_combination -hx, h⟩
    · refine ⟨1 - x, by linear_combination -hx, ?_⟩
      simp only [Complex.sub_re, Complex.one_re]
      linarith [not_le.mp h]
  have hs1 : s - 1 ≠ 0 := by
    intro h
    have : s = 1 := by linear_combination h
    apply hlam; rw [← hs, this]; ring
  have hs0 : s ≠ 0 := by
    intro h; apply hlam; rw [← hs, h]; ring
  -- `β = 0`
  have hβ : β = 0 := by
    have hle : ‖(s - 1) * β‖ ≤ 0 := by
      refine le_zero_of_bound (Y := Y) (a := ‖s‖ * (‖α‖ + D) + G1)
        (b := ‖wr s c (Y + 1)‖) ?_
      intro y hy
      have hy0 : 0 < y := by linarith
      have hw : wr s c y = wr s c (Y + 1) := wr_const hd hY0 hode hs hy (by linarith)
      have hqy := hq s y hy
      set q := s * c y / y - deriv c y with hqdef
      have hn : ‖q‖ * Real.exp (s.re * Real.log y) = ‖wr s c (Y + 1)‖ := by
        rw [← hw, wr, norm_mul, norm_pw]; ring
      have hq' : ‖q‖ = ‖wr s c (Y + 1)‖ * Real.exp (-(s.re * Real.log y)) := by
        rw [← hn, mul_assoc, ← Real.exp_add]; simp
      have hlog : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
      have hq2 : ‖q‖ ≤ ‖wr s c (Y + 1)‖ * y ^ (-(1 / 2 : ℝ)) := by
        rw [hq', Real.rpow_def_of_pos hy0]
        gcongr
        nlinarith
      calc ‖(s - 1) * β‖ = ‖q - (q - (s - 1) * β)‖ := by congr 1; ring
        _ ≤ ‖q‖ + ‖q - (s - 1) * β‖ := norm_sub_le _ _
        _ ≤ _ := by linarith
    have := norm_nonneg ((s - 1) * β)
    have h0 : (s - 1) * β = 0 := norm_le_zero_iff.mp hle
    exact (mul_eq_zero.mp h0).resolve_left hs1
  refine ⟨?_, hβ⟩
  subst hβ
  -- `α = 0`
  set t : ℂ := 1 - s with ht
  have hts : t * (1 - t) = lam := by rw [ht, ← hs]; ring
  have htre : t.re ≤ 1 / 2 := by rw [ht]; simp; linarith
  have ht0 : t ≠ 0 := by
    intro h; apply hlam; rw [← hts, h]; ring
  have hW : ‖wr t c (Y + 1)‖ ≤ 0 := by
    refine le_zero_of_bound (Y := Y) (a := 0) (b := ‖t‖ * (‖α‖ + D) + G1) ?_
    intro y hy
    have hy0 : 0 < y := by linarith
    have hw : wr t c y = wr t c (Y + 1) := wr_const hd hY0 hode hts hy (by linarith)
    have hqy := hq t y hy
    simp only [mul_zero, sub_zero] at hqy
    have hlog : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
    rw [← hw, wr, norm_mul, norm_pw]
    have h1 : Real.exp (t.re * Real.log y) ≤ Real.exp (Real.log y / 2) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have h3 : 1 / y = Real.exp (-Real.log y) := by
      rw [Real.exp_neg, Real.exp_log hy0, one_div]
    have h4 : Real.exp (Real.log y / 2) * Real.exp (-Real.log y) =
        y ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.exp_add, Real.rpow_def_of_pos hy0]; congr 1; ring
    calc _ ≤ Real.exp (Real.log y / 2) * ((‖t‖ * (‖α‖ + D) + G1) / y) := by
          gcongr
      _ = 0 / y + (‖t‖ * (‖α‖ + D) + G1) * y ^ (-(1 / 2 : ℝ)) := by
          rw [zero_div, zero_add, ← h4, div_eq_mul_one_div _ y, h3]; ring
  have hW0 : wr t c (Y + 1) = 0 := norm_le_zero_iff.mp hW
  have hq0 : ∀ y : ℝ, Y < y → t * c y = (y : ℂ) * deriv c y := by
    intro y hy
    have hy0 : 0 < y := by linarith
    have hyc : (y : ℂ) ≠ 0 := by exact_mod_cast hy0.ne'
    have hw : wr t c y = 0 := (wr_const hd hY0 hode hts hy (by linarith)).trans hW0
    rcases mul_eq_zero.mp hw with h | h
    · exact absurd h (pw_ne_zero _ _)
    · rw [sub_eq_zero, div_eq_iff hyc] at h
      linear_combination h
  have hfin : ‖t‖ * ‖α‖ ≤ 0 := by
    refine le_zero_of_bound (Y := Y)
      (a := 4 * D / κ ^ 2 + ‖lam‖ * (‖α‖ + D) + ‖t‖ * (2 * D / κ ^ 2)) (b := 0) ?_
    intro y hy
    have hy1 : 1 < y := by linarith
    have hy0 : 0 < y := by linarith
    have h := hest y hy
    simp only [sub_zero, norm_zero, zero_mul, add_zero] at h
    have h1 : y * ‖deriv c y‖ ≤ (4 * D / κ ^ 2 + ‖lam‖ * (‖α‖ + D)) / y := by
      calc y * ‖deriv c y‖ ≤ y * (4 * D / (κ ^ 2 * y ^ 2) + ‖lam‖ * (‖α‖ + D) / y ^ 2) :=
            mul_le_mul_of_nonneg_left h hy0.le
        _ = _ := by field_simp
    have h2 : ‖t‖ * ‖c y‖ = y * ‖deriv c y‖ := by
      have := congrArg norm (hq0 y hy)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy0] at this
      exact this
    have h3 : ‖α‖ ≤ ‖c y‖ + (2 * D / κ ^ 2) / y := by
      have hb := hbd y hy.le
      simp only [mul_zero, sub_zero] at hb
      have e2 := exp_le_aux hκ hy0
      have : D * Real.exp (-κ * y) ≤ (2 * D / κ ^ 2) / y := by
        calc _ ≤ D * (2 / (κ ^ 2 * y ^ 2)) := mul_le_mul_of_nonneg_left e2 hD
          _ = (2 * D / κ ^ 2) / y ^ 2 := by field_simp
          _ ≤ _ := by
            apply div_le_div_of_nonneg_left (by positivity) hy0 (by nlinarith)
      calc ‖α‖ = ‖c y - (c y - α)‖ := by congr 1; ring
        _ ≤ ‖c y‖ + ‖c y - α‖ := norm_sub_le _ _
        _ ≤ _ := by linarith
    calc ‖t‖ * ‖α‖ ≤ ‖t‖ * (‖c y‖ + (2 * D / κ ^ 2) / y) :=
          mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
      _ = ‖t‖ * ‖c y‖ + ‖t‖ * (2 * D / κ ^ 2) / y := by ring
      _ ≤ (4 * D / κ ^ 2 + ‖lam‖ * (‖α‖ + D)) / y + ‖t‖ * (2 * D / κ ^ 2) / y := by
          rw [h2]; gcongr
      _ = _ := by ring
  have : ‖α‖ ≤ 0 := by
    have htn : 0 < ‖t‖ := norm_pos_iff.mpr ht0
    by_contra hc
    push Not at hc
    nlinarith
  exact norm_le_zero_iff.mp this

end EulerODEAffine

open EulerODEAffine in
/-- **(E2)** A solution of `y² c'' + λ c = 0` (`λ ≠ 0`) on `(Y, ∞)` of the form
`α + β y + O(e^{-κ y})` has `α = β = 0`. -/
theorem euler_ode_affine_zero {c : ℝ → ℂ} {lam : ℂ} (hlam : lam ≠ 0) {Y : ℝ}
    (hd : ContDiffOn ℝ 2 c (Set.Ioi Y))
    (hode : ∀ y : ℝ, Y < y → (y : ℂ) ^ 2 * deriv (deriv c) y + lam * c y = 0)
    {α β : ℂ} {D κ : ℝ} (hκ : 0 < κ)
    (hbd : ∀ y : ℝ, Y ≤ y → ‖c y - α - (y : ℂ) * β‖ ≤ D * Real.exp (-κ * y)) :
    α = 0 ∧ β = 0 :=
  core (Y := max Y 1) (hd.mono (Set.Ioi_subset_Ioi (le_max_left _ _))) (le_max_right _ _)
    (fun y hy => hode y (lt_of_le_of_lt (le_max_left _ _) hy)) hlam hκ
    (fun y hy => hbd y ((le_max_left _ _).trans hy))

end DirichletWeylBound.POS
