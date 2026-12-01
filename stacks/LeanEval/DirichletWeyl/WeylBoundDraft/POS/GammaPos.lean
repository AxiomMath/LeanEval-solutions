module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.Analysis.RCLike.Sqrt
public import LeanEval.DirichletWeyl.WeylBoundDraft.SelectedGammaUncompletion

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.POS
open Complex

lemma gammaℝ_conj (s : ℂ) : Gammaℝ (starRingEnd ℂ s) = starRingEnd ℂ (Gammaℝ s) := by
  rw [Gammaℝ_def, Gammaℝ_def, map_mul]
  have h1 : (-(starRingEnd ℂ) s / 2) = starRingEnd ℂ (-s / 2) := by rw [map_div₀, map_neg, map_ofNat]
  have h2 : (starRingEnd ℂ) s / 2 = starRingEnd ℂ (s / 2) := by rw [map_div₀, map_ofNat]
  have hx : (Real.pi : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg Real.pi_pos.le]; exact Real.pi_pos.ne
  rw [h1, h2, Complex.cpow_conj _ _ hx, Complex.Gamma_conj]
  simp

lemma gammaℝ_real_pos {t : ℝ} (ht : 0 < t) : ∃ r : ℝ, 0 < r ∧ Gammaℝ (t : ℂ) = r := by
  refine ⟨Real.pi ^ (-t / 2) * Real.Gamma (t / 2), by positivity, ?_⟩
  rw [Gammaℝ_def]
  have : (-(t : ℂ) / 2) = ((-t / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [this, ← Complex.ofReal_cpow Real.pi_pos.le]
  have h2 : ((t : ℂ) / 2) = ((t / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [h2, Complex.Gamma_ofReal]
  push_cast; ring

/-- The spectral order `ν = √(1/4 - λ)` is real of absolute value `< 1/2` or purely imaginary. -/
lemma sqrt_cases {L : ℝ} (hL : 0 < L) :
    (∃ t : ℝ, |t| < 1/2 ∧ Complex.sqrt (1/4 - (L : ℂ)) = t) ∨
      (∃ t : ℝ, Complex.sqrt (1/4 - (L : ℂ)) = t * I) := by
  have e : (1/4 - (L : ℂ)) = ((1/4 - L : ℝ) : ℂ) := by push_cast; ring
  rcases le_or_gt 0 (1/4 - L) with h | h
  · left
    refine ⟨Real.sqrt (1/4 - L), ?_, ?_⟩
    · rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_lt' (by norm_num)]
      linarith
    · rw [e, Complex.sqrt_of_nonneg (by exact_mod_cast h)]
      simp
  · right
    refine ⟨Real.sqrt (L - 1/4), ?_⟩
    have e2 : (1/4 - (L : ℂ)) = -((L - 1/4 : ℝ) : ℂ) := by push_cast; ring
    rw [e2, Complex.sqrt_neg_of_nonneg (by exact_mod_cast (by linarith : (0:ℝ) ≤ L - 1/4)),
      Complex.sqrt_of_nonneg (by exact_mod_cast (by linarith : (0:ℝ) ≤ L - 1/4))]
    simp [mul_comm]

/-- The Gamma pair at `s = 1/2` is a positive real (both parities), for `λ > 0`. -/
lemma gammaPair_pos (δ : Bool) {L : ℝ} (hL : 0 < L) :
    ∃ r : ℝ, 0 < r ∧
      SelectedGammaUncompletion.gammaPair δ (Complex.sqrt (1/4 - (L : ℂ))) (1/2) = r := by
  have hs : ∃ s : ℝ, 1/2 ≤ s ∧ (1/2 : ℂ) + SelectedGammaUncompletion.shift δ = s := by
    cases δ
    · exact ⟨1/2, le_rfl, by simp [SelectedGammaUncompletion.shift]⟩
    · exact ⟨3/2, by norm_num, by simp [SelectedGammaUncompletion.shift]; norm_num⟩
  obtain ⟨s, hs1, hs2⟩ := hs
  have key : SelectedGammaUncompletion.gammaPair δ (Complex.sqrt (1/4 - (L : ℂ))) (1/2) =
      Gammaℝ (s + Complex.sqrt (1/4 - (L : ℂ))) * Gammaℝ (s - Complex.sqrt (1/4 - (L : ℂ))) := by
    unfold SelectedGammaUncompletion.gammaPair
    rw [← hs2]
  rw [key]
  rcases sqrt_cases hL with ⟨t, ht, h⟩ | ⟨t, h⟩
  · rw [h]
    have h1 : (0:ℝ) < s + t := by have := neg_abs_le t; linarith
    have h2 : (0:ℝ) < s - t := by have := le_abs_self t; linarith
    obtain ⟨r1, hr1, e1⟩ := gammaℝ_real_pos h1
    obtain ⟨r2, hr2, e2⟩ := gammaℝ_real_pos h2
    refine ⟨r1 * r2, mul_pos hr1 hr2, ?_⟩
    push_cast at e1 e2
    rw [e1, e2]; push_cast; ring
  · rw [h]
    have hne : Gammaℝ (s + t * I) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
    have hc : Gammaℝ (s - t * I) = starRingEnd ℂ (Gammaℝ (s + t * I)) := by
      rw [← gammaℝ_conj]; congr 1; simp [Complex.ext_iff]
    refine ⟨Complex.normSq (Gammaℝ (s + t * I)), Complex.normSq_pos.mpr hne, ?_⟩
    rw [hc, Complex.mul_conj]
end DirichletWeylBound.POS
