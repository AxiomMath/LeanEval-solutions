module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

set_option maxSynthPendingDepth 3

/-!
# Euler ODE with exponential decay

A solution of `y² a'' = c a` on `(0,∞)` which decays exponentially at `∞` vanishes identically.

Proof: the energy `E(y) = ‖a‖² + ‖y a'‖²` satisfies `y E' ≥ -(3+‖c‖) E`, hence
`E(y) yⁿ` is monotone for `n ≥ 3 + ‖c‖`; but exponential decay of `a` forces
exponential decay of `a'` (mean value estimates using `a'' = c a / y²`), so `E(y) yⁿ → 0`.
-/

@[expose] public section
open scoped ContDiff
open Filter Topology

noncomputable section
namespace DirichletWeylBound.POS

namespace EulerODE

/-- The energy `‖a‖² + ‖y a'‖²`. -/
def energy (a : ℝ → ℂ) (y : ℝ) : ℝ := ‖a y‖ ^ 2 + ‖(y : ℂ) * deriv a y‖ ^ 2

lemma diff_aux {a : ℝ → ℂ} (hd : ContDiffOn ℝ 2 a (Set.Ioi 0)) :
    (∀ y : ℝ, 0 < y → DifferentiableAt ℝ a y) ∧
      (∀ y : ℝ, 0 < y → DifferentiableAt ℝ (deriv a) y) := by
  have h2 : ContDiffOn ℝ (1 + 1) a (Set.Ioi 0) := by
    have : (2 : WithTop ℕ∞) = 1 + 1 := by norm_num
    rwa [← this]
  rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi] at h2
  obtain ⟨h1, -, h3⟩ := h2
  have h3' : DifferentiableOn ℝ (deriv a) (Set.Ioi 0) := h3.differentiableOn (by simp)
  exact ⟨fun y hy => h1.differentiableAt (isOpen_Ioi.mem_nhds hy),
    fun y hy => h3'.differentiableAt (isOpen_Ioi.mem_nhds hy)⟩

lemma inner_ofReal_mul (y : ℝ) (x z : ℂ) :
    inner ℝ x ((y : ℂ) * z) = y * inner ℝ x z := by
  rw [← Complex.real_smul, real_inner_smul_right]

lemma energy_hasDerivAt {a : ℝ → ℂ} (hd : ContDiffOn ℝ 2 a (Set.Ioi 0)) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (energy a)
      (2 * inner ℝ (a y) (deriv a y) +
        2 * inner ℝ ((y : ℂ) * deriv a y) (deriv a y + (y : ℂ) * deriv (deriv a) y)) y := by
  obtain ⟨da, dda⟩ := diff_aux hd
  have ha : HasDerivAt a (deriv a y) y := (da y hy).hasDerivAt
  have hb : HasDerivAt (deriv a) (deriv (deriv a) y) y := (dda y hy).hasDerivAt
  have hid : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 y := by
    exact (Complex.ofRealCLM.hasDerivAt (x := y)).congr_deriv (by simp)
  have hq := hid.mul hb
  have h1 := ha.norm_sq
  have h2 := hq.norm_sq
  have hE : energy a = fun t : ℝ => ‖a t‖ ^ 2 + ‖(t : ℂ) * deriv a t‖ ^ 2 := rfl
  rw [hE]
  refine (h1.add h2).congr_deriv ?_
  simp only [one_mul, Pi.mul_apply]

lemma energy_deriv_bound {a : ℝ → ℂ} {c : ℂ}
    (hode : ∀ y : ℝ, 0 < y → (y:ℂ)^2 * deriv (deriv a) y = c * a y) {y : ℝ} (hy : 0 < y) :
    -(3 + ‖c‖) * energy a y ≤ y *
      (2 * inner ℝ (a y) (deriv a y) +
        2 * inner ℝ ((y : ℂ) * deriv a y) (deriv a y + (y : ℂ) * deriv (deriv a) y)) := by
  have e1 : y * inner ℝ (a y) (deriv a y) = inner ℝ (a y) ((y : ℂ) * deriv a y) := by
    rw [inner_ofReal_mul]
  have e2 : y * inner ℝ ((y : ℂ) * deriv a y) (deriv a y + (y : ℂ) * deriv (deriv a) y) =
      inner ℝ ((y : ℂ) * deriv a y) ((y : ℂ) * deriv a y + c * a y) := by
    rw [← inner_ofReal_mul]
    congr 1
    have := hode y hy
    rw [← this]; ring
  have e3 : y * (2 * inner ℝ (a y) (deriv a y) +
        2 * inner ℝ ((y : ℂ) * deriv a y) (deriv a y + (y : ℂ) * deriv (deriv a) y)) =
      2 * inner ℝ (a y) ((y : ℂ) * deriv a y) +
        2 * inner ℝ ((y : ℂ) * deriv a y) ((y : ℂ) * deriv a y + c * a y) := by
    rw [mul_add, ← mul_assoc, ← mul_assoc, mul_comm y 2, mul_assoc, mul_assoc, e1, e2]
  rw [e3]
  set p := a y
  set q := (y : ℂ) * deriv a y
  have i1 : |inner ℝ p q| ≤ ‖p‖ * ‖q‖ := abs_real_inner_le_norm _ _
  have i2 : inner ℝ q (q + c * p) = ‖q‖ ^ 2 + inner ℝ q (c * p) := by
    rw [inner_add_right, real_inner_self_eq_norm_sq]
  have i3 : |inner ℝ q (c * p)| ≤ ‖q‖ * (‖c‖ * ‖p‖) := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [norm_mul c p]
  have hE : energy a y = ‖p‖ ^ 2 + ‖q‖ ^ 2 := rfl
  rw [i2, hE]
  have := abs_le.mp i1
  have := abs_le.mp i3
  have hc := norm_nonneg c
  have hp := norm_nonneg p
  have hq := norm_nonneg q
  nlinarith [sq_nonneg (‖p‖ - ‖q‖), mul_nonneg hc (sq_nonneg (‖p‖ - ‖q‖)),
    mul_nonneg hp hq, mul_nonneg hc (mul_nonneg hp hq)]

/-- `energy a y * y ^ n` is monotone on `(0,∞)` for `n ≥ 3 + ‖c‖`. -/
lemma energy_mono {a : ℝ → ℂ} {c : ℂ} (hd : ContDiffOn ℝ 2 a (Set.Ioi 0))
    (hode : ∀ y : ℝ, 0 < y → (y:ℂ)^2 * deriv (deriv a) y = c * a y) {n : ℕ}
    (hn : 3 + ‖c‖ ≤ n) :
    MonotoneOn (fun y => energy a y * y ^ n) (Set.Ioi 0) := by
  have hder : ∀ y : ℝ, 0 < y → HasDerivAt (fun y => energy a y * y ^ n)
      ((2 * inner ℝ (a y) (deriv a y) +
        2 * inner ℝ ((y : ℂ) * deriv a y) (deriv a y + (y : ℂ) * deriv (deriv a) y)) * y ^ n
        + energy a y * (n * y ^ (n - 1))) y := by
    intro y hy
    exact (energy_hasDerivAt hd hy).mul (hasDerivAt_pow n y)
  have hdiff : ∀ y ∈ Set.Ioi (0:ℝ), DifferentiableAt ℝ (fun y => energy a y * y ^ n) y :=
    fun y hy => (hder y hy).differentiableAt
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    (fun y hy => (hdiff y hy).continuousAt.continuousWithinAt) ?_ ?_
  · rw [interior_Ioi]; exact fun y hy => (hdiff y hy).differentiableWithinAt
  · intro y hy
    rw [interior_Ioi] at hy
    have hy' : (0:ℝ) < y := hy
    rw [(hder y hy').deriv]
    have hb := energy_deriv_bound hode hy'
    have hE : 0 ≤ energy a y := by unfold energy; positivity
    have hyn : 0 < y ^ n := pow_pos hy' n
    obtain _ | m := n
    · have : (3:ℝ) + ‖c‖ ≤ 0 := by exact_mod_cast hn
      linarith [norm_nonneg c]
    · simp only [Nat.add_sub_cancel]
      set D := 2 * inner ℝ (a y) (deriv a y) +
        2 * inner ℝ ((y : ℂ) * deriv a y) (deriv a y + (y : ℂ) * deriv (deriv a) y)
      have : 0 ≤ y * (D * y ^ (m + 1) + energy a y * ((↑(m + 1)) * y ^ m)) := by
        have : y * (D * y ^ (m + 1) + energy a y * ((↑(m + 1)) * y ^ m)) =
            y ^ (m + 1) * (y * D + (m + 1) * energy a y) := by
          push_cast; ring
        rw [this]
        refine mul_nonneg hyn.le ?_
        push_cast at hn
        nlinarith
      exact nonneg_of_mul_nonneg_right this hy'

/-- Exponential decay of `a` gives exponential decay of `a'`. -/
lemma deriv_decay {a : ℝ → ℂ} {c : ℂ} (hd : ContDiffOn ℝ 2 a (Set.Ioi 0))
    (hode : ∀ y : ℝ, 0 < y → (y:ℂ)^2 * deriv (deriv a) y = c * a y)
    {A b Y : ℝ} (hdec : ∀ y : ℝ, Y ≤ y → ‖a y‖ ≤ A * Real.exp (-b*y)) (hb : 0 < b) :
    ∀ y : ℝ, max Y 1 ≤ y → ‖deriv a y‖ ≤ (2 + ‖c‖) * A * Real.exp (-b*y) := by
  obtain ⟨da, dda⟩ := diff_aux hd
  intro y hy
  have hy1 : 1 ≤ y := (le_max_right _ _).trans hy
  have hy0 : 0 < y := by linarith
  have hYy : Y ≤ y := (le_max_left _ _).trans hy
  have hA : 0 ≤ A := by
    have := hdec y hYy
    have h0 := norm_nonneg (a y)
    by_contra h
    replace h := not_le.mp h
    have : A * Real.exp (-b*y) < 0 := mul_neg_of_neg_of_pos h (Real.exp_pos _)
    linarith
  set D := ‖c‖ * A * Real.exp (-b*y) with hD
  -- bound on a'' on [y, y+1]
  have hbd : ∀ s ∈ Set.Icc y (y+1), ‖deriv (deriv a) s‖ ≤ D := by
    intro s hs
    have hs1 : 1 ≤ s := hy1.trans hs.1
    have hs0 : 0 < s := by linarith
    have h := hode s hs0
    have hn : ‖deriv (deriv a) s‖ = ‖c‖ * ‖a s‖ / s ^ 2 := by
      have : ‖(s:ℂ)^2 * deriv (deriv a) s‖ = ‖c * a s‖ := by rw [h]
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs0.le] at this
      field_simp
      linarith
    rw [hn]
    have has : ‖a s‖ ≤ A * Real.exp (-b*y) :=
      (hdec s (hYy.trans hs.1)).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith [hs.1])) hA)
    have hs2 : 1 ≤ s ^ 2 := one_le_pow₀ hs1
    rw [div_le_iff₀ (by linarith)]
    calc ‖c‖ * ‖a s‖ ≤ ‖c‖ * (A * Real.exp (-b*y)) := by gcongr
      _ = D := by rw [hD]; ring
      _ ≤ D * s ^ 2 := le_mul_of_one_le_right (by positivity) hs2
  have hconv : Convex ℝ (Set.Icc y (y+1)) := convex_Icc _ _
  have hyI : y ∈ Set.Icc y (y+1) := ⟨le_rfl, by linarith⟩
  have hy1I : y + 1 ∈ Set.Icc y (y+1) := ⟨by linarith, le_rfl⟩
  have hD0 : 0 ≤ D := by positivity
  -- a' is D-Lipschitz on [y,y+1]
  have hlip : ∀ s ∈ Set.Icc y (y+1), ‖deriv a s - deriv a y‖ ≤ D := by
    intro s hs
    have := Convex.norm_image_sub_le_of_norm_deriv_le
      (f := deriv a) (C := D)
      (fun x hx => dda x (by linarith [hx.1])) hbd hconv hyI hs
    refine this.trans ?_
    have : ‖s - y‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (by linarith [hs.1])]; linarith [hs.2]
    nlinarith
  -- g s = a s - s * a' y
  have hg := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := fun s : ℝ => a s - (s : ℂ) * deriv a y) (C := D)
    (fun x hx => by
      have := da x (by linarith [hx.1])
      exact this.sub ((Complex.ofRealCLM.hasDerivAt (x := x)).mul_const _).differentiableAt)
    (fun x hx => by
      have hx0 : 0 < x := by linarith [hx.1]
      have hh : HasDerivAt (fun s : ℝ => a s - (s : ℂ) * deriv a y) (deriv a x - deriv a y) x := by
        have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := by
          exact (Complex.ofRealCLM.hasDerivAt (x := x)).congr_deriv (by simp)
        exact ((da x hx0).hasDerivAt.sub (h1.mul_const (deriv a y))).congr_deriv (by simp)
      rw [hh.deriv]; exact hlip x hx) hconv hyI hy1I
  have hdecy : ‖a y‖ ≤ A * Real.exp (-b*y) := hdec y hYy
  have hdecy1 : ‖a (y+1)‖ ≤ A * Real.exp (-b*y) :=
    (hdec (y+1) (by linarith)).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith)) hA)
  have heq : deriv a y = a (y+1) - a y - ((a (y+1) - (((y+1:ℝ):ℂ)) * deriv a y) -
      (a y - (y:ℂ) * deriv a y)) := by push_cast; ring
  have hn1 : ‖a (y+1) - (((y+1:ℝ):ℂ)) * deriv a y - (a y - (y:ℂ) * deriv a y)‖ ≤ D := by
    have : ‖(y + 1 : ℝ) - y‖ = 1 := by simp
    simpa [this] using hg
  calc ‖deriv a y‖ ≤ ‖a (y+1)‖ + ‖a y‖ + D := by
        rw [heq]
        refine (norm_sub_le _ _).trans ?_
        gcongr
        exact norm_sub_le _ _
    _ ≤ (2 + ‖c‖) * A * Real.exp (-b*y) := by
        rw [hD]; nlinarith

end EulerODE

open EulerODE in
/-- A solution of the Euler equation `y² a'' = c a` on `(0,∞)` with exponential decay vanishes. -/
theorem euler_ode_decay_eq_zero {a : ℝ → ℂ} {c : ℂ}
    (hd : ContDiffOn ℝ 2 a (Set.Ioi 0))
    (hode : ∀ y : ℝ, 0 < y → (y:ℂ)^2 * deriv (deriv a) y = c * a y)
    {A b Y : ℝ} (hb : 0 < b) (hdec : ∀ y : ℝ, Y ≤ y → ‖a y‖ ≤ A * Real.exp (-b*y)) :
    ∀ y : ℝ, 0 < y → a y = 0 := by
  intro y0 hy0
  set n : ℕ := ⌈3 + ‖c‖⌉₊ with hn
  have hn' : 3 + ‖c‖ ≤ n := Nat.le_ceil _
  have hmono := energy_mono hd hode hn'
  have hdd := deriv_decay hd hode hdec hb
  set B := (2 + ‖c‖) * A
  have hE0 : energy a y0 = 0 := by
    by_contra hne
    have hpos : 0 < energy a y0 := lt_of_le_of_ne (by unfold energy; positivity) (Ne.symm hne)
    set F := energy a y0 * y0 ^ n
    have hF : 0 < F := by positivity
    -- g y → 0
    have hlim : Tendsto (fun y : ℝ => (A ^ 2 * y ^ (n:ℝ) + B ^ 2 * y ^ ((n + 2 : ℕ) : ℝ)) *
        Real.exp (-(2 * b) * y)) atTop (𝓝 0) := by
      have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n:ℝ) (2 * b) (by positivity)).const_mul (A ^ 2)
      have h2 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((n + 2 : ℕ):ℝ) (2 * b)
        (by positivity)).const_mul (B ^ 2)
      have := h1.add h2
      simp only [mul_zero, add_zero] at this
      refine this.congr (fun y => by ring)
    have hev := (hlim.eventually (gt_mem_nhds hF))
    obtain ⟨R, hR⟩ := eventually_atTop.mp
      (hev.and (eventually_ge_atTop (max (max Y 1) y0)))
    obtain ⟨hlt, hge⟩ := hR (max R (max (max Y 1) y0)) (le_max_left _ _)
    set y := max R (max (max Y 1) y0)
    have hyY : max Y 1 ≤ y := le_trans (le_max_left (max Y 1) y0) (le_max_right R _)
    have hyy0 : y0 ≤ y := le_trans (le_max_right (max Y 1) y0) (le_max_right R _)
    have hy1 : 1 ≤ y := (le_max_right _ _).trans hyY
    have hypos : 0 < y := by linarith
    have hm := hmono (Set.mem_Ioi.mpr hy0) (Set.mem_Ioi.mpr hypos) hyy0
    simp only at hm
    have h1 : ‖a y‖ ≤ A * Real.exp (-b*y) := hdec y ((le_max_left _ _).trans hyY)
    have h2 : ‖(y:ℂ) * deriv a y‖ ≤ y * (B * Real.exp (-b*y)) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hypos.le]
      gcongr
      exact hdd y hyY
    have hexp : Real.exp (-b*y) ^ 2 = Real.exp (-(2*b) * y) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hEy : energy a y ≤ (A ^ 2 + y ^ 2 * B ^ 2) * Real.exp (-(2*b) * y) := by
      unfold energy
      have s1 : ‖a y‖ ^ 2 ≤ (A * Real.exp (-b*y)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have s2 : ‖(y:ℂ) * deriv a y‖ ^ 2 ≤ (y * (B * Real.exp (-b*y))) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h2 2
      calc _ ≤ (A * Real.exp (-b*y)) ^ 2 + (y * (B * Real.exp (-b*y))) ^ 2 := add_le_add s1 s2
        _ = _ := by rw [← hexp]; ring
    have hrp1 : y ^ (n:ℝ) = y ^ n := Real.rpow_natCast y n
    have hrp2 : y ^ ((n + 2 : ℕ) : ℝ) = y ^ n * y ^ 2 := by
      rw [Real.rpow_natCast, pow_add]
    rw [hrp1, hrp2] at hlt
    have : energy a y * y ^ n ≤ (A ^ 2 * y ^ n + B ^ 2 * (y ^ n * y ^ 2)) *
        Real.exp (-(2 * b) * y) := by
      calc energy a y * y ^ n ≤ (A ^ 2 + y ^ 2 * B ^ 2) * Real.exp (-(2*b) * y) * y ^ n := by
            gcongr
        _ = _ := by ring
    linarith
  have : ‖a y0‖ ^ 2 ≤ 0 := by
    have := hE0; unfold energy at this; nlinarith [sq_nonneg ‖(y0:ℂ) * deriv a y0‖, sq_nonneg ‖a y0‖]
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (a y0)])

end DirichletWeylBound.POS
