module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.MixedModelDefs

set_option maxSynthPendingDepth 3

/-!
# The scalar `normalizedSFactor` in closed form

`normalizedSFactor (2N) (4N) τ · 4N = 1 / (-i · 8N² · (-1/τ))^{1/2}` — the Jacobi-theta factor.
-/

@[expose] public section

noncomputable section

namespace DirichletWeylBound.POS.Unit.Xi

open UpperHalfPlane TernaryThetaFourierInversion TernaryThetaFourierIntegral TernaryThetaAffineCoordinates

lemma arg_ne_pi_of_re_pos {w : ℂ} (h : 0 < w.re) : w.arg ≠ Real.pi := by
  intro h'
  rw [Complex.arg_eq_pi_iff] at h'
  linarith [h'.1]

lemma cpow_half_mul_self {x : ℂ} (hx : x ≠ 0) : x ^ (1 / 2 : ℂ) * x ^ (1 / 2 : ℂ) = x := by
  rw [← Complex.cpow_add _ _ hx]; norm_num

lemma ofReal_mul_cpow {c : ℝ} (hc : 0 < c) {w : ℂ} (hw : w ≠ 0) (r : ℂ) :
    ((c : ℂ) * w) ^ r = (c : ℂ) ^ r * w ^ r := by
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hc' hw), Complex.log_ofReal_mul hc hw, add_mul, Complex.exp_add,
    Complex.ofReal_log hc.le, ← Complex.cpow_def_of_ne_zero hc', ← Complex.cpow_def_of_ne_zero hw]

/-- the principal `(u/2)^{1/2}`-form of `factor (-1/τ)`. -/
lemma factor_inverted (τ : ℍ) :
    factor (inverted τ) = ((‖(τ : ℂ)‖ : ℝ) : ℂ) * ((-Complex.I * τ) / 2) ^ (1 / 2 : ℂ) := by
  have hτ : (τ : ℂ) ≠ 0 := τ.ne_zero
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  set u : ℂ := -Complex.I * τ with hu
  have hu0 : u ≠ 0 := by simp [hu, hτ]
  have hu2 : u / 2 ≠ 0 := by simpa using hu0
  have h0 : (Real.pi : ℂ) / coefficient (inverted τ) 0 = u / 2 := by
    rw [coefficient_zero, inverted_coe, hu]
    field_simp
    ring_nf
    simp [Complex.I_sq]
  have h1 : (Real.pi : ℂ) / coefficient (inverted τ) 1 = u / 2 := by
    rw [coefficient_one]; exact h0
  have h2 : (Real.pi : ℂ) / coefficient (inverted τ) 2 = (starRingEnd ℂ) (u / 2) := by
    rw [coefficient_two, inverted_coe, hu]
    simp only [map_div₀, map_mul, Complex.conj_I, map_neg, map_ofNat, Complex.star_def]
    field_simp
    ring_nf
    simp [Complex.I_sq]
  have hs : (u / 2) ^ (1 / 2 : ℂ) * (u / 2) ^ (1 / 2 : ℂ) = u / 2 := cpow_half_mul_self hu2
  have hre : 0 < (u / 2).re := by simpa [hu] using τ.im_pos
  have hconj : ((starRingEnd ℂ) (u / 2)) ^ (1 / 2 : ℂ) = (starRingEnd ℂ) ((u / 2) ^ (1 / 2 : ℂ)) := by
    rw [Complex.conj_cpow _ _ (arg_ne_pi_of_re_pos hre), show (starRingEnd ℂ) (1 / 2 : ℂ) = 1 / 2 by rw [map_div₀, map_one, map_ofNat]]
  have hnorm : ((u / 2) ^ (1 / 2 : ℂ)) * (starRingEnd ℂ) ((u / 2) ^ (1 / 2 : ℂ)) =
      ((‖u / 2‖ : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have : ‖(u / 2) ^ (1 / 2 : ℂ)‖ * ‖(u / 2) ^ (1 / 2 : ℂ)‖ = ‖u / 2‖ := by
      rw [← norm_mul, hs]
    push_cast
    rw [sq]; exact_mod_cast this
  have hnu : ‖u / 2‖ = ‖(τ : ℂ)‖ / 2 := by
    simp [hu, norm_div]
  unfold factor
  rw [Fin.prod_univ_three, h0, h1, h2, hconj]
  calc 2 * ((u / 2) ^ (1 / 2 : ℂ) * (u / 2) ^ (1 / 2 : ℂ) * (starRingEnd ℂ) ((u / 2) ^ (1 / 2 : ℂ)))
      = 2 * ((u / 2) ^ (1 / 2 : ℂ) * ((u / 2) ^ (1 / 2 : ℂ) * (starRingEnd ℂ) ((u / 2) ^ (1 / 2 : ℂ)))) := by ring
    _ = _ := by
      rw [hnorm, hnu]; push_cast; ring

lemma real_cpow_half {c : ℝ} (hc : 0 ≤ c) : ((c : ℝ) : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt c : ℂ) := by
  have : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [this, ← Complex.ofReal_cpow hc, ← Real.sqrt_eq_rpow]

lemma normalizedSFactor_mul (N : ℕ) [NeZero N] (τ : ℍ) :
    TernaryThetaRectangularEvenPoisson.normalizedSFactor (width N) (period N) τ * (4 * N) =
      1 / (-Complex.I * (8 * (N : ℂ) ^ 2 * (inverted τ : ℂ))) ^ (1 / 2 : ℂ) := by
  have hτ : (τ : ℂ) ≠ 0 := τ.ne_zero
  have hρ : 0 < ‖(τ : ℂ)‖ := norm_pos_iff.mpr hτ
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  set u : ℂ := -Complex.I * τ with hu
  have hu0 : u ≠ 0 := by simp [hu, hτ]
  have hure : 0 < u.re := by simpa [hu] using τ.im_pos
  have hsq : (Real.sqrt (inverted τ).im : ℂ) / (Real.sqrt τ.im : ℂ) = ((‖(τ : ℂ)‖ : ℝ) : ℂ)⁻¹ := by
    rw [POS.Equiv.sqrt_im_inverted]
    have : (Real.sqrt τ.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr τ.im_pos).ne'
    have h2 : ((‖(τ : ℂ)‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
    push_cast
    field_simp
  have hL : TernaryThetaRectangularEvenPoisson.normalizedSFactor (width N) (period N) τ =
      (u / 2) ^ (1 / 2 : ℂ) / (8 * (N : ℂ) ^ 2) := by
    unfold TernaryThetaRectangularEvenPoisson.normalizedSFactor
    rw [hsq, factor_inverted, ← hu]
    have h2 : ((‖(τ : ℂ)‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
    simp only [width, period]
    push_cast
    field_simp
    ring
  have hq : -Complex.I * (8 * (N : ℂ) ^ 2 * (inverted τ : ℂ)) = (8 * (N : ℝ) ^ 2 : ℝ) * u⁻¹ := by
    rw [inverted_coe, hu]
    push_cast
    field_simp
    simp [Complex.I_sq]
  have h8 : (0 : ℝ) < 8 * (N : ℝ) ^ 2 := by positivity
  have hs8 : Real.sqrt (8 * (N : ℝ) ^ 2) = 2 * Real.sqrt 2 * N := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith [this]
  have hu2 : (u / 2) ^ (1 / 2 : ℂ) = (Real.sqrt 2 : ℂ)⁻¹ * u ^ (1 / 2 : ℂ) := by
    have : u / 2 = ((1 / 2 : ℝ) : ℂ) * u := by push_cast; ring
    rw [this, ofReal_mul_cpow (by norm_num) hu0, real_cpow_half (by norm_num), Real.sqrt_div (by norm_num)]
    push_cast
    simp
  have hs2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hs2' : (Real.sqrt 2 : ℂ) ≠ 0 := by
    have := Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)
    exact_mod_cast this.ne'
  rw [hL, hq, ofReal_mul_cpow h8 (inv_ne_zero hu0), Complex.inv_cpow _ _ (arg_ne_pi_of_re_pos hure), hu2,
    real_cpow_half h8.le, hs8]
  have hu12 : u ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; simp [hu0]
  push_cast
  field_simp
  ring

end DirichletWeylBound.POS.Unit.Xi
