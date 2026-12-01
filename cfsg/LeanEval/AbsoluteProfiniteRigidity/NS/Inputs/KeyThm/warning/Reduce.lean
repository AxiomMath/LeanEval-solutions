module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.MvPolynomial.Equiv

/-! # Reduction of exponents modulo `x^q = x` without raising total degree -/

public section

namespace NikolovSegal.KeyThm.Warning

open MvPolynomial

def redExp (q a : ℕ) : ℕ := if a = 0 then 0 else (a - 1) % (q - 1) + 1

theorem redExp_zero (q : ℕ) : redExp q 0 = 0 := by simp [redExp]

theorem redExp_le (q a : ℕ) : redExp q a ≤ a := by
  unfold redExp
  split_ifs with h
  · omega
  · have := Nat.mod_le (a - 1) (q - 1); omega

theorem redExp_lt {q : ℕ} (hq : 2 ≤ q) (a : ℕ) : redExp q a < q := by
  unfold redExp
  split_ifs
  · omega
  · have := Nat.mod_lt (a - 1) (show 0 < q - 1 by omega); omega

theorem pow_redExp {K : Type*} [Field K] [Fintype K] (x : K) (a : ℕ) :
    x ^ redExp (Fintype.card K) a = x ^ a := by
  unfold redExp
  by_cases ha : a = 0
  · simp [ha]
  · rw [if_neg ha]
    by_cases hx : x = 0
    · subst hx; rw [zero_pow (by omega), zero_pow ha]
    · have h1 : x ^ (Fintype.card K - 1) = 1 := FiniteField.pow_card_sub_one_eq_one x hx
      rw [pow_succ, ← pow_eq_pow_mod _ h1]
      conv_rhs => rw [← Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 ha), pow_succ]

/-- Exponent-reduced polynomial. -/
noncomputable def redPoly {K : Type*} [Field K] [Fintype K] {σ : Type*} (P : MvPolynomial σ K) :
    MvPolynomial σ K :=
  ∑ m ∈ P.support, monomial (Finsupp.mapRange (redExp (Fintype.card K)) (redExp_zero _) m)
    (P.coeff m)

theorem eval_redPoly {K : Type*} [Field K] [Fintype K] {σ : Type*} [Fintype σ]
    (P : MvPolynomial σ K) (x : σ → K) : eval x (redPoly P) = eval x P := by
  conv_rhs => rw [P.as_sum]
  rw [redPoly, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [eval_monomial, eval_monomial, Finsupp.prod_fintype _ _ (by simp),
    Finsupp.prod_fintype _ _ (by simp)]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [pow_redExp]

theorem support_redPoly {K : Type*} [Field K] [Fintype K] {σ : Type*}
    (P : MvPolynomial σ K) {m' : σ →₀ ℕ} (h : m' ∈ (redPoly P).support) :
    ∃ m ∈ P.support, m' = Finsupp.mapRange (redExp (Fintype.card K)) (redExp_zero _) m := by
  classical
  unfold redPoly at h
  obtain ⟨m, hm, h2⟩ := Finset.mem_biUnion.1 (MvPolynomial.support_sum h)
  refine ⟨m, hm, ?_⟩
  have := MvPolynomial.support_monomial_subset h2
  simpa using this

end NikolovSegal.KeyThm.Warning
