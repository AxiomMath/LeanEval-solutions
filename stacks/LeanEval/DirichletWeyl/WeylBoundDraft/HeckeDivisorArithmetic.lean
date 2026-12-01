/-
The prime-power gcd and quotient decompositions adapt the arithmetic argument in
Chris Birkbeck, LeanPool/LeanModularForms/HeckeRIngs/GL2/MultiplicationTable.lean
(Apache 2.0), commit 5ef8503f67519fadac685f697648fab71f4512c5.
-/
module
public import Mathlib.Data.Finset.NatDivisors
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring

set_option maxSynthPendingDepth 3

@[expose] public section
namespace DirichletWeylBound.HeckeDivisorArithmetic

/-- Divisor summation factors over a coprime product. -/
theorem sum_mul {R : Type*} [AddCommMonoid R] {m n : ℕ} (hmn : m.Coprime n) (f : ℕ → R) :
    (∑ d ∈ (m*n).divisors, f d)=∑ a ∈ m.divisors, ∑ b ∈ n.divisors, f (a*b) := by
  classical
  open scoped Pointwise in
    rw [Nat.divisors_mul,Finset.mul_def,Finset.sum_image hmn.mul_injOn_divisors,Finset.sum_product]

/-- Peeling a common prime from two positive integers factors their gcd. -/
theorem gcd_prime_pow (p : ℕ) (hp : p.Prime) (a b m n : ℕ) (hm : 0<m) (hn : 0<n)
    (hpm : ¬ p ∣ m) (hpn : ¬ p ∣ n) :
    Nat.gcd (p^a*m) (p^b*n)=p^(min a b)*Nat.gcd m n := by
  have hcopm : (p^a).Coprime m := (hp.coprime_pow_of_not_dvd hpm).symm
  have hcopn : (p^b).Coprime n := (hp.coprime_pow_of_not_dvd hpn).symm
  have hcopg : (p^(min a b)).Coprime (Nat.gcd m n) :=
    (hp.coprime_pow_of_not_dvd (fun h => hpm (h.trans (Nat.gcd_dvd_left m n)))).symm
  apply Nat.eq_of_factorization_eq (Nat.gcd_pos_of_pos_left _ (Nat.mul_pos (pow_pos hp.pos a) hm)).ne'
    (Nat.mul_pos (pow_pos hp.pos (min a b)) (Nat.gcd_pos_of_pos_left _ hm)).ne'
  intro r
  rw [Nat.factorization_gcd (Nat.mul_pos (pow_pos hp.pos a) hm).ne'
      (Nat.mul_pos (pow_pos hp.pos b) hn).ne',
    Nat.factorization_mul_of_coprime hcopm,Nat.factorization_mul_of_coprime hcopn,
    Nat.factorization_mul_of_coprime hcopg,Nat.factorization_gcd hm.ne' hn.ne']
  simp only [Finsupp.inf_apply,Finsupp.add_apply]
  by_cases hr : r=p
  · subst r
    rw [hp.factorization_pow,hp.factorization_pow,hp.factorization_pow]
    simp only [Finsupp.single_apply,Nat.factorization_eq_zero_of_not_dvd hpm,
      Nat.factorization_eq_zero_of_not_dvd hpn,add_zero,min_zero]
    rfl
  · rw [hp.factorization_pow,hp.factorization_pow,hp.factorization_pow]
    simp only [Finsupp.single_apply,Ne.symm hr,ite_false,zero_add]

/-- The quotient in a divisor product splits into its prime-power and coprime factors. -/
theorem quotient_prime_pow (p : ℕ) (hp : 0<p) (a b m n i d : ℕ)
    (hi : i ≤ min a b) (hdm : d ∣ m) (hdn : d ∣ n) :
    (p^a*m)*(p^b*n)/(p^i*d)^2=p^(a+b-2*i)*(m*n/d^2) := by
  have he : p^(a+b)=p^(a+b-2*i)*p^(2*i) := by
    rw [← pow_add]
    congr 1
    omega
  rw [show (p^i*d)^2=p^(2*i)*(d*d) from by ring,
    show (p^a*m)*(p^b*n)=p^(a+b)*(m*n) from by ring,he,
    show p^(a+b-2*i)*p^(2*i)*(m*n)=p^(2*i)*(p^(a+b-2*i)*(m*n)) from by ring,
    Nat.mul_div_mul_left _ _ (pow_pos hp (2*i)),
    Nat.mul_div_assoc _ (Nat.mul_dvd_mul hdm hdn),pow_two]

/-- Removing a square of a good divisor cannot turn a bad product into a good index. -/
theorem quotient_bad (q m n d : ℕ) (hdm : d ∣ m) (hdn : d ∣ n) (hdq : d.Coprime q)
    (hbad : ¬ (m*n).Coprime q) : ¬ (m*n/d^2).Coprime q := by
  intro h
  apply hbad
  have he : d^2*(m*n/d^2)=m*n := Nat.mul_div_cancel' (by simpa only [pow_two] using Nat.mul_dvd_mul hdm hdn)
  rw [← he]
  exact (hdq.pow_left 2).mul_left h

end DirichletWeylBound.HeckeDivisorArithmetic
