module

public import LeanEval.DirichletWeyl.WeylBoundDraft.WeightedDyadic
public import LeanEval.DirichletWeyl.WeylBoundDraft.ThirdDerivativeLog
public import LeanEval.DirichletWeyl.WeylBoundDraft.ZetaWeylEndpoint

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.ZetaPolynomial

/-- Choose the better of the second- and third-derivative block bounds. -/
theorem uniform_block_bound {t : ℝ} (ht : 2 ≤ t) {M K : ℕ} (hM : 1 ≤ M)
    (hMt : (M : ℝ) ≤ 2*t) (hMK : M ≤ K) (hK : K ≤ 2*M) :
    ‖∑ n ∈ Finset.Ioc M K, LogPhaseSums.e t n‖ ≤
      200000*t^(1/6 : ℝ)*(M : ℝ)^(1/2 : ℝ) := by
  have ht0 : 0 < t := by linarith
  have hm0 : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  let r : ℝ := t^(1/6 : ℝ)
  let u : ℝ := Real.sqrt (M : ℝ)
  have hr : 1 ≤ r := Real.one_le_rpow (by linarith) (by norm_num)
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hu : 0 < u := Real.sqrt_pos.mpr hm0
  have hu2 : u^2 = (M : ℝ) := Real.sq_sqrt hm0.le
  have hr3 : r^3 = Real.sqrt t := by
    dsimp [r]
    rw [← Real.rpow_mul_natCast ht0.le, Real.sqrt_eq_rpow]
    norm_num
  have htarget : 200000*t^(1/6 : ℝ)*(M : ℝ)^(1/2 : ℝ) = 200000*r*u := by
    rw [← Real.sqrt_eq_rpow]
  rw [htarget]
  by_cases hsmall : u ≤ r^2
  · have hpiece : (M : ℝ)/r ≤ r*u := by
      apply (div_le_iff₀ hr0).mpr
      nlinarith [mul_le_mul_of_nonneg_left hsmall hu.le]
    have hh := ThirdDerivativeLog.log_block_bound ht hM hMK hK
    rw [Real.rpow_neg ht0.le, ← Real.sqrt_eq_rpow] at hh
    change _ ≤ 80004*(r*u+r⁻¹*(M : ℝ)) at hh
    have he : r⁻¹*(M : ℝ) = (M : ℝ)/r := by ring
    rw [he] at hh
    nlinarith [mul_nonneg hr0.le hu.le]
  · have hbig : r^2 ≤ u := le_of_lt (lt_of_not_ge hsmall)
    have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
    have hfirst : Real.sqrt t ≤ r*u := by
      rw [← hr3]
      nlinarith [mul_le_mul_of_nonneg_left hbig hr0.le]
    have hup : u ≤ 2*Real.sqrt t := by
      apply (sq_le_sq₀ hu.le (by positivity)).mp
      rw [mul_pow, Real.sq_sqrt ht0.le, hu2]
      nlinarith
    have hsecond : (M : ℝ)/Real.sqrt t ≤ 2*u := by
      apply (div_le_iff₀ hs).mpr
      nlinarith [mul_le_mul_of_nonneg_left hup hu.le]
    have hu_le : u ≤ r*u := le_mul_of_one_le_left hu.le hr
    have hh := LogPhaseSums.block_sum_bound ht0 hM hMK hK
    nlinarith [mul_nonneg hr0.le hu.le]

/-- Cut a sequence off at a finite endpoint. -/
def clipped (N : ℕ) (z : ℕ → ℂ) (n : ℕ) : ℂ := if n ≤ N then z n else 0

/-- Clipping commutes with a finite interval sum by taking the minimum endpoint. -/
theorem sum_clipped (L K N : ℕ) (z : ℕ → ℂ) :
    (∑ n ∈ Finset.Icc L K, clipped N z n) = ∑ n ∈ Finset.Icc L (min K N), z n := by
  have hsub : Finset.Icc L (min K N) ⊆ Finset.Icc L K :=
    Finset.Icc_subset_Icc le_rfl (min_le_left _ _)
  have he : (∑ n ∈ Finset.Icc L (min K N), clipped N z n) =
      ∑ n ∈ Finset.Icc L K, clipped N z n := by
    apply Finset.sum_subset hsub
    intro n hn hnot
    have hnL := (Finset.mem_Icc.mp hn).1
    have hnK := (Finset.mem_Icc.mp hn).2
    have hnN : ¬n ≤ N := by
      intro hnN
      exact hnot (Finset.mem_Icc.mpr ⟨hnL,le_min hnK hnN⟩)
    simp [clipped,hnN]
  rw [← he]
  apply Finset.sum_congr rfl
  intro n hn
  simp [clipped, (Finset.mem_Icc.mp hn).2.trans (min_le_right _ _)]

/-- Weighted dyadic assembly with block hypotheses required only below a finite
endpoint. The clipping argument supplies every large dyadic block automatically. -/
theorem weighted_finite_bound (N : ℕ) (hN : 1 ≤ N) (B : ℝ) (hB : 0 ≤ B)
    (z : ℕ → ℂ) (hfirst : ‖z 1‖ ≤ B)
    (hblocks : ∀ M K : ℕ, 1 ≤ M → M ≤ N → M ≤ K → K ≤ 2*M → K ≤ N →
      ‖∑ n ∈ Finset.Ioc M K, z n‖ ≤ B*(M : ℝ)^(1/2 : ℝ)) :
    ‖∑ n ∈ Finset.Icc 1 N, (((n : ℝ)^(-(1/2 : ℝ)) : ℝ) : ℂ)*z n‖ ≤
      (2+1/Real.log 2)*B*(1+Real.log (N : ℝ)) := by
  have h0 : ‖clipped N z 1‖ ≤ B := by simpa [clipped,hN] using hfirst
  have hblock : ∀ j K : ℕ, 2^j ≤ K → K ≤ 2^(j+1) →
      ‖∑ n ∈ Finset.Icc (2^j+1) K, clipped N z n‖ ≤ B*((2^j : ℕ):ℝ)^(1/2 : ℝ) := by
    intro j K hlow hupp
    rw [sum_clipped]
    by_cases hJN : 2^j ≤ N
    · have hI : Finset.Icc (2^j+1) (min K N) = Finset.Ioc (2^j) (min K N) := by ext n; simp
      rw [hI]
      apply hblocks (2^j) (min K N) (Nat.one_le_pow j 2 (by omega)) hJN (le_min hlow hJN)
        _ (min_le_right _ _)
      have he : 2^(j+1) = 2*(2^j) := by ring
      exact (min_le_left _ _).trans (hupp.trans_eq he)
    · have hemp : Finset.Icc (2^j+1) (min K N) = ∅ := by
        apply Finset.Icc_eq_empty_of_lt
        exact lt_of_le_of_lt (min_le_right _ _) (by omega)
      rw [hemp,Finset.sum_empty,norm_zero]
      positivity
  have hh := WeightedDyadic.norm_inverse_sqrt_sum_le_log (clipped N z) B hB h0 hblock N hN
  have he : (∑ n ∈ Finset.Icc 1 N, (((n : ℝ)^(-(1/2 : ℝ)) : ℝ) : ℂ)*clipped N z n) =
      ∑ n ∈ Finset.Icc 1 N, (((n : ℝ)^(-(1/2 : ℝ)) : ℝ) : ℂ)*z n := by
    apply Finset.sum_congr rfl
    intro n hn
    rw [clipped,ite_eq_left (Finset.mem_Icc.mp hn).2]
  rwa [he] at hh

/-- Actual cancellation of the critical-line Dirichlet polynomial up to any
endpoint at most twice the height. -/
theorem weighted_phase_bound {t : ℝ} (ht : 2 ≤ t) (N : ℕ) (hN : 1 ≤ N)
    (hNt : (N : ℝ) ≤ 2*t) :
    ‖∑ n ∈ Finset.Icc 1 N, (((n : ℝ)^(-(1/2 : ℝ)) : ℝ) : ℂ)*LogPhaseSums.e t n‖ ≤
      (2+1/Real.log 2)*(200000*t^(1/6 : ℝ))*(1+Real.log (N : ℝ)) := by
  have hr : 1 ≤ t^(1/6 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  apply weighted_finite_bound N hN _ (by positivity) (LogPhaseSums.e t)
  · rw [LogPhaseSums.norm_e]
    linarith
  · intro M K hM hMN hMK hK _
    exact uniform_block_bound ht hM ((by exact_mod_cast hMN : (M:ℝ) ≤ N).trans hNt) hMK hK

/-- Convert the normalized phase back to the genuine complex powers. -/
theorem polynomial_bound {t : ℝ} (ht : 2 ≤ t) (N : ℕ) (hN : 1 ≤ N)
    (hNt : (N : ℝ) ≤ 2*t) :
    ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ)^(-(1/2+Complex.I*t))‖ ≤
      (2+1/Real.log 2)*(200000*t^(1/6 : ℝ))*(1+Real.log (N : ℝ)) := by
  have he : (∑ n ∈ Finset.Icc 1 N, (n : ℂ)^(-(1/2+Complex.I*t))) =
      ∑ n ∈ Finset.Icc 1 N, (((n : ℝ)^(-(1/2 : ℝ)) : ℝ) : ℂ)*LogPhaseSums.e t n := by
    apply Finset.sum_congr rfl
    intro n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from (Finset.mem_Icc.mp hn).1)
    simpa only [Complex.ofReal_natCast, LogPhaseSums.e] using LogPhase.cpow_eq_weight_mul_phase t hn0
  rw [he]
  exact weighted_phase_bound ht N hN hNt

lemma log_ceil_bound {t : ℝ} (ht : 2 ≤ t) :
    1+Real.log (⌈t⌉₊ : ℝ) ≤ (1+Real.log 2)*(1+Real.log t) := by
  have ht0 : 0 < t := by linarith
  have hN0 : (0 : ℝ) < ⌈t⌉₊ := ht0.trans_le (Nat.le_ceil t)
  have hNt : (⌈t⌉₊ : ℝ) ≤ 2*t := by linarith [Nat.ceil_lt_add_one ht0.le]
  have hh := Real.log_le_log hN0 hNt
  rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) ht0.ne'] at hh
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlt : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  nlinarith [mul_nonneg hl2 hlt]

/-- The actual long-polynomial Weyl estimate, with no cancellation hypotheses. -/
theorem polynomialWeylBound : ZetaWeylEndpoint.PolynomialWeylBound := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(2+1/Real.log 2)*200000*(1+Real.log 2),by positivity,?_⟩
  intro t ht
  have ht0 : 0 < t := by linarith
  have hN : 1 ≤ ⌈t⌉₊ := Nat.ceil_pos.mpr ht0
  have hNt : (⌈t⌉₊ : ℝ) ≤ 2*t := by linarith [Nat.ceil_lt_add_one ht0.le]
  apply (polynomial_bound ht ⌈t⌉₊ hN hNt).trans
  calc
    (2+1/Real.log 2)*(200000*t^(1/6 : ℝ))*(1+Real.log (⌈t⌉₊ : ℝ)) ≤
        (2+1/Real.log 2)*(200000*t^(1/6 : ℝ))*((1+Real.log 2)*(1+Real.log t)) :=
      mul_le_mul_of_nonneg_left (log_ceil_bound ht) (by positivity)
    _ = _ := by ring

end DirichletWeylBound.ZetaPolynomial
