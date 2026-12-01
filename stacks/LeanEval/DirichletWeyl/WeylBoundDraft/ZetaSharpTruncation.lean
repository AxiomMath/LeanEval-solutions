module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BernoulliEuler
public import LeanEval.DirichletWeyl.WeylBoundDraft.BernoulliTail

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.ZetaSharpTruncation

open Complex MeasureTheory Set

noncomputable def critical (t : ℝ) : ℂ := 1 / 2 + I * t
noncomputable def tailConstant : ℝ := 4 * ∑' k : ℤ, ‖bernoulliTwoCoeff k‖ / |(k : ℝ)|

lemma tailConstant_nonneg : 0 ≤ tailConstant := by
  unfold tailConstant
  positivity

lemma critical_re (t : ℝ) : (critical t).re = 1 / 2 := by simp [critical]
lemma critical_im (t : ℝ) : (critical t).im = t := by simp [critical]

lemma norm_critical_le {t : ℝ} (ht : 2 ≤ t) : ‖critical t‖ ≤ 2 * t := by
  have h := norm_add_le (1 / 2 : ℂ) (I * t)
  norm_num [norm_mul, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ t)] at h
  unfold critical
  linarith

lemma norm_critical_add_one_le {t : ℝ} (ht : 2 ≤ t) : ‖critical t + 1‖ ≤ 2 * t := by
  have he : critical t + 1 = (3 / 2 : ℂ) + I * t := by unfold critical; ring
  rw [he]
  have h := norm_add_le (3 / 2 : ℂ) (I * t)
  norm_num [norm_mul, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ t)] at h
  linarith

lemma norm_critical_sub_one_lower {t : ℝ} (ht : 0 ≤ t) : t ≤ ‖critical t - 1‖ := by
  have h := Complex.abs_im_le_norm (critical t - 1)
  simpa [critical_im, abs_of_nonneg ht] using h

lemma norm_cpow_critical {x : ℝ} (hx : 0 < x) (t a : ℝ) :
    ‖(x : ℂ) ^ ((a : ℂ) - critical t)‖ = x ^ (a - 1 / 2) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp [critical_re]

lemma norm_bernoulli_remainder_le {t : ℝ} {N : ℕ} (ht : 2 ≤ t) (hN : t ≤ N) :
    ‖∫ x in Ioi (N : ℝ), (periodizedBernoulli 2 (x : UnitAddCircle) : ℂ) *
      (x : ℂ) ^ (-critical t - 2)‖ ≤ tailConstant * (N : ℝ) ^ (-(5 / 2 : ℝ)) := by
  have he : -critical t - 2 = NonstationaryTail.exponent t := by
    unfold critical NonstationaryTail.exponent
    ring
  simpa only [he, BernoulliTail.integrand, tailConstant] using BernoulliTail.norm_integral_le ht hN

lemma rpow_shift {x : ℝ} (hx : 0 < x) (a b : ℝ) : x ^ a * x ^ b = x ^ (a + b) :=
  (Real.rpow_add hx _ _).symm

/-- Absolute Euler remainder at a truncation length comparable to the height. -/
theorem norm_zeta_sub_sum_le {t : ℝ} {N : ℕ} (ht : 2 ≤ t)
    (hN : t ≤ N) (hNupper : (N : ℝ) ≤ 2 * t) :
    ‖riemannZeta (critical t) - ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-critical t)‖ ≤
      (4 + 2 * tailConstant) * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have htpos : 0 < t := by linarith
  have hNpos : (0 : ℝ) < N := htpos.trans_le hN
  have hNnat : 1 ≤ N := by exact_mod_cast (show (0 : ℝ) < N from hNpos)
  have hs : 0 < (critical t).re := by rw [critical_re]; norm_num
  have hs1 : critical t ≠ 1 := by
    intro h
    have hh := congrArg Complex.re h
    rw [critical_re] at hh
    norm_num at hh
  have heuler := BernoulliEuler.zeta_second_order_euler hNnat hs hs1
  have hpow (a : ℝ) : ‖(N : ℂ) ^ ((a : ℂ) - critical t)‖ = (N : ℝ) ^ (a - 1 / 2) :=
    norm_cpow_critical hNpos t a
  have hscale1 : (N : ℝ) * (N : ℝ) ^ (-(3 / 2 : ℝ)) = (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
    nth_rw 1 [← Real.rpow_one (N : ℝ)]
    rw [rpow_shift hNpos]
    norm_num
  have hscale2 : (N : ℝ) ^ 2 * (N : ℝ) ^ (-(5 / 2 : ℝ)) = (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast (N : ℝ) 2, rpow_shift hNpos]
    norm_num
  have hscale0 : (N : ℝ) ^ (1 / 2 : ℝ) = (N : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
    nth_rw 2 [← Real.rpow_one (N : ℝ)]
    rw [rpow_shift hNpos]
    norm_num
  have hpole : ‖(N : ℂ) ^ (1 - critical t) / (critical t - 1)‖ ≤
      2 * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [norm_div]
    have hn : ‖(N : ℂ) ^ (1 - critical t)‖ = (N : ℝ) ^ (1 / 2 : ℝ) := by
      have := hpow 1
      rw [Complex.ofReal_one] at this
      rw [this]; norm_num
    rw [hn]
    calc
      _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) / t :=
        div_le_div_of_nonneg_left (by positivity) htpos (norm_critical_sub_one_lower htpos.le)
      _ ≤ _ := by
        rw [div_le_iff₀ htpos, hscale0]
        nlinarith [Real.rpow_pos_of_pos hNpos (-(1 / 2 : ℝ))]
  have hhalf : ‖(1 / 2 : ℂ) * (N : ℂ) ^ (-critical t)‖ =
      (1 / 2 : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [norm_mul]
    have hn : ‖(N : ℂ) ^ (-critical t)‖ = (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
      simpa using hpow 0
    rw [hn]
    norm_num
  have hderiv : ‖(critical t / 12) * (N : ℂ) ^ (-critical t - 1)‖ ≤
      (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have hn : ‖(N : ℂ) ^ (-critical t - 1)‖ = (N : ℝ) ^ (-(3 / 2 : ℝ)) := by
      have hh := hpow (-1)
      norm_num at hh
      rw [show -critical t - 1 = -1 - critical t by ring]
      exact hh
    rw [norm_mul, norm_div, hn]
    norm_num only [norm_ofNat]
    calc
      _ ≤ (N : ℝ) * (N : ℝ) ^ (-(3 / 2 : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hh := norm_critical_le ht
        linarith
      _ = _ := hscale1
  have hrem : ‖(critical t * (critical t + 1) / 2) * ∫ x in Ioi (N : ℝ),
      (periodizedBernoulli 2 (x : UnitAddCircle) : ℂ) * (x : ℂ) ^ (-critical t - 2)‖ ≤
      2 * tailConstant * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [norm_mul, norm_div, norm_mul]
    norm_num only [norm_ofNat]
    have hc : ‖critical t‖ * ‖critical t + 1‖ / 2 ≤ 2 * (N : ℝ) ^ 2 := by
      have h := mul_le_mul (norm_critical_le ht) (norm_critical_add_one_le ht)
        (norm_nonneg _) (by positivity : (0 : ℝ) ≤ 2 * t)
      have hh : t ^ 2 ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ htpos.le hN 2
      nlinarith
    calc
      _ ≤ (2 * (N : ℝ) ^ 2) * (tailConstant * (N : ℝ) ^ (-(5 / 2 : ℝ))) :=
        mul_le_mul hc (norm_bernoulli_remainder_le ht hN) (norm_nonneg _) (by positivity)
      _ = 2 * tailConstant * ((N : ℝ) ^ 2 * (N : ℝ) ^ (-(5 / 2 : ℝ))) := by ring
      _ = _ := by rw [hscale2]
  rw [heuler]
  have hid (S A B C D : ℂ) : S + A - B + C - D - S = A - B + C - D := by ring
  rw [hid]
  have htri (a b c d : ℂ) : ‖a - b + c - d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
    have h1 := norm_sub_le a b
    have h2 := norm_add_le (a - b) c
    have h3 := norm_sub_le (a - b + c) d
    linarith
  calc
    _ ≤ ‖(N : ℂ) ^ (1 - critical t) / (critical t - 1)‖ +
        ‖(1 / 2 : ℂ) * (N : ℂ) ^ (-critical t)‖ +
        ‖(critical t / 12) * (N : ℂ) ^ (-critical t - 1)‖ +
        ‖(critical t * (critical t + 1) / 2) * ∫ x in Ioi (N : ℝ),
          (periodizedBernoulli 2 (x : UnitAddCircle) : ℂ) * (x : ℂ) ^ (-critical t - 2)‖ :=
      htri _ _ _ _
    _ ≤ _ := by rw [hhalf]; nlinarith [Real.rpow_pos_of_pos hNpos (-(1 / 2 : ℝ))]

/-- A length-`ceil t` Dirichlet polynomial approximates zeta with absolute error O(t⁻¹ᐟ²). -/
theorem zeta_sharp_long_truncation : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 2 ≤ t →
    ‖riemannZeta (1 / 2 + I * t) -
      ∑ n ∈ Finset.Icc 1 ⌈t⌉₊, (n : ℂ) ^ (-(1 / 2 + I * t))‖ ≤ C * t ^ (-(1 / 2 : ℝ)) := by
  have hC : 0 < 4 + 2 * tailConstant := by linarith [tailConstant_nonneg]
  refine ⟨4 + 2 * tailConstant, hC, ?_⟩
  intro t ht
  have htpos : 0 < t := by linarith
  have hupper : (⌈t⌉₊ : ℝ) ≤ 2 * t := by
    have h := Nat.ceil_lt_add_one htpos.le
    linarith
  exact (norm_zeta_sub_sum_le ht (Nat.le_ceil t) hupper).trans
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos htpos (Nat.le_ceil t) (by norm_num)) hC.le)

end DirichletWeylBound.ZetaSharpTruncation
