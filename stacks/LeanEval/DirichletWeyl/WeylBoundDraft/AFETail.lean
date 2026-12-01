module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AFESeries
public import LeanEval.DirichletWeyl.WeylBoundDraft.AFEWeight
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompletedKernel
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.AFETail

open Complex MeasureTheory Set

/-- Integral comparison for a negative real power beyond a positive integer cutoff. -/
theorem power_tail_le_integral {a : ℝ} (ha : a < -1) (N : ℕ) (hN : 1 ≤ N) :
    (∑' k : ℕ, ((k + N + 1 : ℕ) : ℝ) ^ a) ≤ -(N : ℝ) ^ (a + 1) / (a + 1) := by
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hm : AntitoneOn (fun x : ℝ => x ^ a) (Ici (N : ℝ)) := by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow_of_nonpos (hN0.trans_le hx) hxy (by linarith)
  have h := hm.tsum_comp_add_le_integral N (integrableOn_Ioi_rpow_of_lt ha hN0)
    (fun x hx => Real.rpow_nonneg (hN0.le.trans hx.le) _)
  simpa only [integral_Ioi_rpow_of_lt ha hN0] using h

/-- The decay exponent needed for every positive integer Mellin shift has tail constant one. -/
theorem power_tail_le (m : ℕ) (hm : 1 ≤ m) (N : ℕ) (hN : 1 ≤ N) :
    (∑' k : ℕ, ((k + N + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ) - 2 * m)) ≤
      (N : ℝ) ^ ((1 / 2 : ℝ) - 2 * m) := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have ha : -(1 / 2 : ℝ) - 2 * m < -1 := by linarith
  have h := power_tail_le_integral ha N hN
  have he : -(1 / 2 : ℝ) - 2 * m + 1 = -((2 : ℝ) * m - 1 / 2) := by ring
  have hexp : -(1 / 2 : ℝ) - 2 * m + 1 = (1 / 2 : ℝ) - 2 * m := by ring
  calc
    _ ≤ -(N : ℝ) ^ (-(1 / 2 : ℝ) - 2 * m + 1) /
        (-(1 / 2 : ℝ) - 2 * m + 1) := h
    _ = (N : ℝ) ^ ((1 / 2 : ℝ) - 2 * m) / ((2 : ℝ) * m - 1 / 2) := by
      rw [he, neg_div_neg_eq]
      rw [← hexp, he]
    _ ≤ _ := div_le_self (by positivity) (by linarith)

/-- The scaling of the Mellin weight contributes precisely one conductor power. -/
theorem sqrt_scaling_rpow (q n m : ℕ) :
    ((n : ℝ) / Real.sqrt (q : ℝ)) ^ (-(2 * (m : ℝ))) =
      (q : ℝ) ^ m * (n : ℝ) ^ (-(2 * (m : ℝ))) := by
  have hs : (Real.sqrt (q : ℝ)) ^ ((2 : ℝ) * m) = (q : ℝ) ^ m := by
    rw [Real.rpow_mul (Real.sqrt_nonneg _), Real.rpow_two,
      Real.sq_sqrt (Nat.cast_nonneg _), Real.rpow_natCast]
  rw [Real.div_rpow (Nat.cast_nonneg _) (Real.sqrt_nonneg _),
    Real.rpow_neg (Real.sqrt_nonneg _), hs, div_inv_eq_mul, mul_comm]

/-- A pointwise power majorant supplies both summability and the finite-cutoff error. -/
theorem norm_tsum_sub_sum_Icc_le (f : ℕ → ℂ) (hf0 : f 0 = 0)
    (m : ℕ) (hm : 1 ≤ m) (A : ℝ) (hA : 0 ≤ A)
    (hf : ∀ n : ℕ, ‖f n‖ ≤ A * (n : ℝ) ^ (-(1 / 2 : ℝ) - 2 * m))
    (N : ℕ) (hN : 1 ≤ N) :
    ‖(∑' n : ℕ, f n) - ∑ n ∈ Finset.Icc 1 N, f n‖ ≤
      A * (N : ℝ) ^ ((1 / 2 : ℝ) - 2 * m) := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hp : Summable (fun n : ℕ => (n : ℝ) ^ (-(1 / 2 : ℝ) - 2 * m)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hs : Summable f := (hp.mul_left A).of_norm_bounded hf
  have hnorm : Summable (fun k : ℕ => ‖f (k + (N + 1))‖) :=
    (summable_nat_add_iff (f := fun n => ‖f n‖) (N + 1)).mpr hs.norm
  have hpow : Summable (fun k : ℕ => ((k + (N + 1) : ℕ) : ℝ) ^
      (-(1 / 2 : ℝ) - 2 * m)) := (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^
        (-(1 / 2 : ℝ) - 2 * m)) (N + 1)).mpr hp
  have hpartial : (∑ n ∈ Finset.range (N + 1), f n) =
      ∑ n ∈ Finset.Icc 1 N, f n := by
    have h := Finset.sum_Ico_eq_sub f (show 1 ≤ N + 1 by omega)
    simpa [Finset.Ico_add_one_right_eq_Icc, hf0] using h.symm
  have htail : (∑' n : ℕ, f n) - ∑ n ∈ Finset.Icc 1 N, f n =
      ∑' k : ℕ, f (k + (N + 1)) := by
    have h := hs.sum_add_tsum_nat_add (N + 1)
    rw [hpartial] at h
    exact (eq_sub_of_add_eq' h).symm
  rw [htail]
  calc
    _ ≤ ∑' k : ℕ, ‖f (k + (N + 1))‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' k : ℕ, A * ((k + (N + 1) : ℕ) : ℝ) ^
        (-(1 / 2 : ℝ) - 2 * m) :=
      hnorm.tsum_le_tsum (fun k => hf _) (hpow.mul_left A)
    _ = A * ∑' k : ℕ, ((k + (N + 1) : ℕ) : ℝ) ^
        (-(1 / 2 : ℝ) - 2 * m) := tsum_mul_left
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (by simpa [Nat.add_assoc] using power_tail_le m hm N hN) hA

/-- The genuine AFE summand has arbitrary integer power decay, uniformly in conductor. -/
theorem exists_term_bound (m : ℕ) (hm : 1 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q]
      (χ : DirichletCharacter ℂ q) (t : ℝ) (n : ℕ),
      ‖AFESeries.term χ t n‖ ≤ C * ((q : ℝ) * (1 + |t|)) ^ m *
        (n : ℝ) ^ (-(1 / 2 : ℝ) - 2 * m) := by
  obtain ⟨C, hC, hweight⟩ := AFEWeight.exists_weight_decay m hm
  refine ⟨C, hC, ?_⟩
  intro q _ χ t n
  by_cases hn : n = 0
  · subst n
    rw [AFESeries.term_zero, norm_zero]
    positivity
  have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hqR : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hW := hweight q χ t ((n : ℝ) / Real.sqrt (q : ℝ))
    (div_pos hnR (Real.sqrt_pos.mpr hqR))
  rw [sqrt_scaling_rpow] at hW
  have hc : ‖χ (n : ZMod q) * (n : ℂ) ^ (-CompletedKernel.centralPoint t)‖ ≤
      (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
    simp only [Complex.neg_re, CompletedKernel.central_re]
    exact mul_le_of_le_one_left (Real.rpow_nonneg hnR.le _) (χ.norm_le_one _)
  calc
    _ = ‖χ (n : ZMod q) * (n : ℂ) ^ (-CompletedKernel.centralPoint t)‖ *
        ‖AFEWeight.weight χ t ((n : ℝ) / Real.sqrt (q : ℝ))‖ := by
      rw [AFESeries.term, ite_eq_right hn, norm_mul]
    _ ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) *
        (C * (1 + |t|) ^ m * ((q : ℝ) ^ m * (n : ℝ) ^ (-(2 * (m : ℝ))))) :=
      mul_le_mul hc hW (norm_nonneg _) (Real.rpow_nonneg hnR.le _)
    _ = _ := by
      rw [sub_eq_add_neg, Real.rpow_add hnR, mul_pow]
      ring

/-- Uniform truncation of the actual weighted series; no summability premise is assumed. -/
theorem exists_weightedSeries_tail (m : ℕ) (hm : 1 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q]
      (χ : DirichletCharacter ℂ q) (t : ℝ) (N : ℕ), 1 ≤ N →
      ‖AFESeries.weightedSeries χ t - AFESeries.smoothPolynomial χ t N‖ ≤
        C * ((q : ℝ) * (1 + |t|)) ^ m *
          (N : ℝ) ^ ((1 / 2 : ℝ) - 2 * m) := by
  obtain ⟨C, hC, hterm⟩ := exists_term_bound m hm
  refine ⟨C, hC, ?_⟩
  intro q _ χ t N hN
  exact norm_tsum_sub_sum_Icc_le (AFESeries.term χ t) (AFESeries.term_zero χ t)
    m hm (C * ((q : ℝ) * (1 + |t|)) ^ m) (by positivity) (hterm q χ t) N hN

end DirichletWeylBound.AFETail
