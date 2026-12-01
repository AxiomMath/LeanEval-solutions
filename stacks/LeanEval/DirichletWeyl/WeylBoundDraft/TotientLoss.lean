module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PrimeFactorLoss
public import Mathlib.Data.Nat.Totient
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
import Mathlib

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.TotientLoss

/-- The elementary loss in replacing phi(q) by q is at most two per distinct prime. -/
theorem modulus_le_two_pow_mul_totient (q : ℕ) :
    (q : ℝ) ≤ (2 : ℝ)^q.primeFactors.card * q.totient := by
  have he : (q.totient : ℝ) = (q : ℝ) * ∏ p ∈ q.primeFactors, (1-(p : ℝ)⁻¹) := by
    have h := congrArg (fun x : ℚ => (x : ℝ)) (Nat.totient_eq_mul_prod_factors q)
    push_cast at h
    exact h
  have hp : (1 : ℝ) ≤ ∏ p ∈ q.primeFactors, (2*(1-(p : ℝ)⁻¹)) := by
    apply Finset.one_le_prod₀
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hi : (p : ℝ)⁻¹ ≤ 1/2 := by
      rw [←one_div]
      apply (div_le_iff₀ (by linarith : (0 : ℝ) < p)).mpr
      linarith
    linarith
  have hh := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg q)
  rw [mul_one,Finset.prod_mul_distrib,Finset.prod_const] at hh
  calc
    (q : ℝ) ≤ q*((2 : ℝ)^q.primeFactors.card * ∏ p ∈ q.primeFactors, (1-(p : ℝ)⁻¹)) := hh
    _ = _ := by rw [he]; ring

/-- Reciprocal totients have only an arbitrarily small extra power of the modulus. -/
theorem exists_reciprocal_totient_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ), q ≠ 0 →
      (q.totient : ℝ)⁻¹ ≤ C*(q : ℝ)^(ε-1) := by
  obtain ⟨C,hC,hb⟩ := exists_primeFactor_loss 2 ε (by norm_num) hε
  refine ⟨C,hC,?_⟩
  intro q hq
  have hq0 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero hq
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hq)
  have hh : (q : ℝ) ≤ C*(q : ℝ)^ε*q.totient :=
    (modulus_le_two_pow_mul_totient q).trans (mul_le_mul_of_nonneg_right (hb q hq) hφ.le)
  have hd : (q.totient : ℝ)⁻¹ ≤ C*(q : ℝ)^ε/(q : ℝ) := by
    apply (le_div_iff₀ hq0).mpr
    apply (inv_mul_le_iff₀ hφ).mpr
    simpa only [mul_comm (q.totient : ℝ)] using hh
  have he : C*(q : ℝ)^ε/(q : ℝ) = C*(q : ℝ)^(ε-1) := by
    rw [Real.rpow_sub hq0,Real.rpow_one]; ring
  exact hd.trans_eq he

end DirichletWeylBound.TotientLoss
