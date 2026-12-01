module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BesselKMellin
public import LeanEval.DirichletWeyl.WeylBoundDraft.BesselKFourierDecay
public import LeanEval.DirichletWeyl.WeylBoundDraft.MellinDilationSeries
public import LeanEval.DirichletWeyl.WeylBoundDraft.MaassMellinCompletion
public import Mathlib.NumberTheory.LSeries.Basic
public import Mathlib.Analysis.PSeries

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.MaassFourierMellin

open Complex MeasureTheory Set

/-- The actual positive-frequency K Fourier series on the imaginary axis. -/
noncomputable def fourier (ν : ℂ) (a : ℝ) (A : ℕ → ℂ) (y : ℝ) : ℂ :=
  (Real.sqrt y : ℂ) * ∑' n : ℕ+, A n.val * BesselK.K ν (a*n.val*y)

lemma summable_coeff_norm {A : ℕ → ℂ} {C : ℝ} {k : ℕ}
    (hA : ∀ n : ℕ, 0 < n → ‖A n‖ ≤ C*(n : ℝ)^k)
    {s : ℂ} (hs : (k : ℝ)+1 < s.re) :
    Summable (fun n : ℕ+ => ‖A n.val‖*(n.val : ℝ)^(-s.re)) := by
  have hm : Summable (fun n : ℕ+ => (n.val : ℝ)^((k : ℝ)-s.re)) :=
    (Real.summable_nat_rpow.mpr (show (k : ℝ)-s.re < -1 by linarith)).subtype
    (fun n : ℕ => 0 < n)
  apply Summable.of_nonneg_of_le (fun n => by positivity) _ (hm.mul_left C)
  intro n
  calc
    _ ≤ C*(n.val : ℝ)^k*(n.val : ℝ)^(-s.re) :=
      mul_le_mul_of_nonneg_right (hA n.val n.pos) (by positivity)
    _ = _ := by
      rw [← Real.rpow_natCast, mul_assoc, ← Real.rpow_add (by exact_mod_cast n.pos)]
      simp only [sub_eq_add_neg]

/-- Polynomial coefficients and actual K decay prove pointwise absolute convergence. -/
theorem summable_fourier {A : ℕ → ℂ} {C : ℝ} (hC : 0 ≤ C) {k : ℕ}
    (hA : ∀ n : ℕ, 0 < n → ‖A n‖ ≤ C*(n : ℝ)^k)
    (ν : ℂ) {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    Summable (fun n : ℕ+ => ‖A n.val * BesselK.K ν (a*n.val*y)‖) := by
  obtain ⟨B,hB,hK⟩ := BesselKFourierDecay.norm_K_exp_decay (mul_pos ha hy) |ν.re|
  have hh : Summable (fun n : ℕ+ => (n.val : ℝ)^k*Real.exp (-(a*y/2)*(n.val : ℝ))) :=
    (Real.summable_pow_mul_exp_neg_nat_mul k
    (show 0 < a*y/2 by positivity)).subtype (fun n : ℕ => 0 < n)
  apply Summable.of_nonneg_of_le (fun n => norm_nonneg _) _ (hh.mul_left (C*B))
  intro n
  rw [norm_mul]
  have hn : 1 ≤ (n.val : ℝ) := by exact_mod_cast n.pos
  have hx : a*y ≤ a*n.val*y := by nlinarith [mul_pos ha hy]
  calc
    _ ≤ (C*(n.val : ℝ)^k)*(B*Real.exp (-(a*n.val*y)/2)) :=
      mul_le_mul (hA n.val n.pos) (hK _ hx ν le_rfl) (norm_nonneg _) (by positivity)
    _ = _ := by rw [show -(a*n.val*y)/2=-(a*y/2)*(n.val : ℝ) by ring]; ring

lemma kernel_fourier (ν : ℂ) (a : ℝ) (A : ℕ → ℂ) (s : ℂ) {y : ℝ} (hy : 0 < y) :
    fourier ν a A y*(y : ℂ)^(s-3/2) =
      (y : ℂ)^(s-1)*(∑' n : ℕ+, A n.val * BesselK.K ν (a*n.val*y)) := by
  unfold fourier
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hy.le]
  norm_num only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  have hp : (y : ℂ)^(1/2 : ℂ)*(y : ℂ)^(s-3/2) = (y : ℂ)^(s-1) := by
    rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hy.ne')]
    congr 1; ring
  linear_combination (∑' n : ℕ+, A n.val * BesselK.K ν (a*n.val*y))*hp

lemma LSeries_eq_positive (A : ℕ → ℂ) (s : ℂ) :
    LSeries A s = ∑' n : ℕ+, A n.val/(n.val : ℂ)^s := by
  unfold LSeries
  rw [← tsum_subtype_eq_of_support_subset (s := {n : ℕ | 0 < n})]
  · apply tsum_congr
    intro n
    exact LSeries.term_of_ne_zero (Nat.ne_of_gt n.property) A s
  · intro n hn
    by_contra h
    have h0 : n = 0 := by simpa only [Set.mem_ofPred_eq,not_lt,Nat.le_zero] using h
    subst n
    simp at hn

/-- Right-half-plane absolute convergence of the actual Fourier-series Mellin integral. -/
theorem integrable {A : ℕ → ℂ} {C : ℝ} {k : ℕ}
    (hA : ∀ n : ℕ, 0 < n → ‖A n‖ ≤ C*(n : ℝ)^k)
    {ν s : ℂ} (hν : |ν.re| < s.re) (hs : (k : ℝ)+1 < s.re)
    {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun y : ℝ => fourier ν a A y*(y : ℂ)^(s-3/2)) (Ioi 0) := by
  have hf : MellinConvergent (fun y : ℝ => BesselK.K ν (a*y)) s := by
    simpa only [MellinConvergent, smul_eq_mul] using BesselKMellin.integrable hν ha
  have h := MellinDilationSeries.convergent hf (fun n : ℕ+ => by exact_mod_cast n.pos)
    (summable_coeff_norm hA hs)
  apply h.congr_fun _ measurableSet_Ioi
  intro y hy
  simpa only [mul_assoc, smul_eq_mul] using (kernel_fourier ν a A s hy).symm

/-- Exact original K Fourier Mellin transform, including its two Gamma factors and LSeries. -/
theorem integral {A : ℕ → ℂ} {C : ℝ} {k : ℕ}
    (hA : ∀ n : ℕ, 0 < n → ‖A n‖ ≤ C*(n : ℝ)^k)
    {ν s : ℂ} (hν : |ν.re| < s.re) (hs : (k : ℝ)+1 < s.re)
    {a : ℝ} (ha : 0 < a) :
    (∫ y : ℝ in Ioi 0, fourier ν a A y*(y : ℂ)^(s-3/2)) =
      (2 : ℂ)^(s-2)*(a : ℂ)^(-s)*Complex.Gamma ((s+ν)/2)*Complex.Gamma ((s-ν)/2)*LSeries A s := by
  have hf : MellinConvergent (fun y : ℝ => BesselK.K ν (a*y)) s := by
    simpa only [MellinConvergent, smul_eq_mul] using BesselKMellin.integrable hν ha
  have h := MellinDilationSeries.hasSum hf (fun n : ℕ+ => by exact_mod_cast n.pos)
    (summable_coeff_norm hA hs)
  have hK : mellin (fun y : ℝ => BesselK.K ν (a*y)) s =
      (2 : ℂ)^(s-2)*(a : ℂ)^(-s)*Complex.Gamma ((s+ν)/2)*Complex.Gamma ((s-ν)/2) := by
    simpa only [mellin, smul_eq_mul] using BesselKMellin.integral hν ha
  rw [hK] at h
  rw [LSeries_eq_positive]
  rw [← tsum_mul_left]
  calc
    _ = mellin (fun y : ℝ => ∑' n : ℕ+, A n.val*BesselK.K ν (a*((n.val : ℝ)*y))) s := by
      refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
      simpa only [smul_eq_mul, mul_assoc] using kernel_fourier ν a A s hy
    _ = _ := by
      rw [← h.tsum_eq]
      apply tsum_congr
      intro n
      rw [Complex.cpow_neg]
      push_cast
      ring

/-- The conductor-normalized Mellin integral equals the genuine Gamma/LSeries expression
where both initial integrals converge. -/
theorem completed_eq {A : ℕ → ℂ} {C : ℝ} {k : ℕ}
    (hA : ∀ n : ℕ, 0 < n → ‖A n‖ ≤ C*(n : ℝ)^k)
    {ν s : ℂ} (hν : |ν.re| < s.re) (hs : (k : ℝ)+1 < s.re)
    {a : ℝ} (ha : 0 < a) (Q : ℝ) :
    MaassMellinCompletion.completed (fourier ν a A) Q s =
      (Q : ℂ)^(s-1/2) * ((2 : ℂ)^(s-2)*(a : ℂ)^(-s)*
        Complex.Gamma ((s+ν)/2)*Complex.Gamma ((s-ν)/2)*LSeries A s) := by
  rw [MaassMellinCompletion.completed, integral hA hν hs ha]

end DirichletWeylBound.MaassFourierMellin
