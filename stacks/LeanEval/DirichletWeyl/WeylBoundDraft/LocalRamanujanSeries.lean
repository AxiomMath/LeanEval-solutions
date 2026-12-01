module

public import LeanEval.DirichletWeyl.WeylBoundDraft.RamanujanPrimeSquare
public import LeanEval.DirichletWeyl.WeylBoundDraft.LocalGeometricSeries

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.LocalRamanujanSeries

open Complex CompleteCharacterSumTrivial RamanujanPrimeSquare LocalGeometricSeries

variable {p : ℕ} [Fact p.Prime]

/-- Ramanujan coefficients with the actual complex Dirichlet weight and an arbitrary unit phase. -/
noncomputable def term (k : ℕ) (η : ℕ → ℂ) (s : ℂ) (n : ℕ) : ℂ :=
  η n * ramanujan ((p : ZMod (p^k))^n) * (p : ℂ)^(-(n : ℂ)*s)

noncomputable def series (k : ℕ) (η : ℕ → ℂ) (s : ℂ) : ℂ := ∑' n : ℕ, term (p := p) k η s n

theorem norm_coefficient_le (k : ℕ) (hk : k = 1 ∨ k = 2) (n : ℕ) :
    ‖ramanujan ((p : ZMod (p^k))^n)‖ ≤ (p : ℝ)^(min k n) := by
  rcases hk with rfl | rfl
  · have aux (q : ℕ) [NeZero q] (hq : q = p) :
        ‖ramanujan ((p : ZMod q)^n)‖ ≤ (p : ℝ)^(min 1 n) := by
      subst q
      exact norm_prime_natPow_le n
    exact aux (p^1) (pow_one p)
  · exact norm_square_natPow_le n

theorem norm_term_le (k : ℕ) (hk : k = 1 ∨ k = 2) (η : ℕ → ℂ)
    (hη : ∀ n, ‖η n‖ ≤ 1) (s : ℂ) {σ : ℝ} (hσ : σ ≤ s.re) (n : ℕ) :
    ‖term (p := p) k η s n‖ ≤ weight p k σ n := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hp0 : (0 : ℝ) < p := zero_lt_one.trans_le hp
  have hc : ‖(p : ℂ)^(-(n : ℂ)*s)‖ = (p : ℝ)^(-(n : ℝ)*s.re) := by
    rw [←Complex.ofReal_natCast, norm_cpow_eq_rpow_re_of_pos hp0]
    simp
  rw [term,norm_mul,norm_mul,hc]
  calc
    _ ≤ 1 * (p : ℝ)^(min k n) * (p : ℝ)^(-(n : ℝ)*σ) := by
      apply mul_le_mul
      · exact mul_le_mul (hη n) (norm_coefficient_le k hk n) (norm_nonneg _) (by norm_num)
      · apply Real.rpow_le_rpow_of_exponent_le hp
        nlinarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
      · positivity
      · positivity
    _ = _ := by rw [one_mul]; rfl

theorem summable_norm_term (k : ℕ) (hk : k = 1 ∨ k = 2) (η : ℕ → ℂ)
    (hη : ∀ n, ‖η n‖ ≤ 1) (s : ℂ) (hs : 1/2 < s.re) :
    Summable (fun n : ℕ => ‖term (p := p) k η s n‖) := by
  exact Summable.of_nonneg_of_le (fun n => norm_nonneg _) (norm_term_le k hk η hη s le_rfl)
    (summable_weight (Fact.out : p.Prime).two_le k hs)

theorem norm_series_half_le (k : ℕ) (hk : k = 1 ∨ k = 2) (η : ℕ → ℂ)
    (hη : ∀ n, ‖η n‖ ≤ 1) (s : ℂ) {σ : ℝ} (hσ : 1/2 < σ) (hs : σ ≤ s.re) :
    ‖series (p := p) k η s‖ ≤ (p : ℝ)^((k : ℝ)/2)*geometricConstant (σ-1/2) := by
  have ht := summable_norm_term (p := p) k hk η hη s (hσ.trans_le hs)
  exact (norm_tsum_le_tsum_norm ht).trans (((ht.tsum_le_tsum (norm_term_le k hk η hη s hs)
    (summable_weight (Fact.out : p.Prime).two_le k hσ))).trans (half_sum_bound (Fact.out : p.Prime).two_le k hσ))

theorem norm_series_strong_le (k : ℕ) (hk : k = 1 ∨ k = 2) (η : ℕ → ℂ)
    (hη : ∀ n, ‖η n‖ ≤ 1) (s : ℂ) {σ : ℝ} (hσ : 1 < σ) (hs : σ ≤ s.re) :
    ‖series (p := p) k η s‖ ≤ geometricConstant (σ-1) := by
  have ht := summable_norm_term (p := p) k hk η hη s (by linarith)
  exact (norm_tsum_le_tsum_norm ht).trans (((ht.tsum_le_tsum (norm_term_le k hk η hη s hs)
    (summable_weight (Fact.out : p.Prime).two_le k (by linarith)))).trans (strong_sum_bound (Fact.out : p.Prime).two_le k hσ))

end DirichletWeylBound.LocalRamanujanSeries
