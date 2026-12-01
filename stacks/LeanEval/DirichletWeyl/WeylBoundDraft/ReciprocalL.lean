module

public import LeanEval.DirichletWeyl.WeylBoundDraft.RightLine
public import Mathlib.NumberTheory.LSeries.Dirichlet

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.ReciprocalL

open Complex

/-- The reciprocal in the absolutely convergent half-plane is the genuine Möbius-twisted series. -/
theorem inv_LFunction_eq_moebius {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    (χ.LFunction s)⁻¹ = LSeries ((fun n : ℕ => χ (n : ZMod q)) *
      (fun n : ℕ => (ArithmeticFunction.moebius n : ℂ))) s := by
  rw [χ.LFunction_eq_LSeries hs]
  exact (inv_eq_of_mul_eq_one_right (DirichletCharacter.LSeries.mul_mu_eq_one χ hs))

/-- Uniform reciprocal bound, including the imprimitive principal character (Euler factors removed). -/
theorem norm_inv_LFunction_le {a : ℝ} (ha : 1 < a) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : a ≤ s.re) :
    ‖(χ.LFunction s)⁻¹‖ ≤ rightLineMajorant a := by
  let f : ℕ → ℂ := (fun n : ℕ => χ (n : ZMod q)) *
    (fun n : ℕ => (ArithmeticFunction.moebius n : ℂ))
  have hf (n : ℕ) : ‖f n‖ ≤ 1 := by
    dsimp [f]
    rw [norm_mul]
    have hm : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
    exact (mul_le_mul (χ.norm_le_one _) hm (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hsum : Summable (fun n : ℕ => ‖LSeries.term (fun _ => (1 : ℂ)) (a : ℂ) n‖) :=
    (LSeriesSummable_of_bounded_of_one_lt_real (f := fun _ => (1 : ℂ)) (m := 1)
      (fun _ _ => by simp) ha).norm
  have hmajor (n : ℕ) : ‖LSeries.term f s n‖ ≤ ‖LSeries.term (fun _ => (1 : ℂ)) (a : ℂ) n‖ := by
    apply (LSeries.norm_term_le (g := fun _ => (1 : ℂ)) s (by simpa using hf n)).trans
    exact LSeries.norm_term_le_of_re_le_re _ (by simpa using hs) n
  have hfsum := hsum.of_nonneg_of_le (fun n => norm_nonneg (LSeries.term f s n)) hmajor
  rw [inv_LFunction_eq_moebius χ (ha.trans_le hs)]
  change ‖∑' n, LSeries.term f s n‖ ≤ _
  exact (norm_tsum_le_tsum_norm hfsum).trans (hfsum.tsum_le_tsum hmajor hsum)

end DirichletWeylBound.ReciprocalL
