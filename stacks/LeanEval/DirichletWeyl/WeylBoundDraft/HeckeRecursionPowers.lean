module
public import LeanEval.DirichletWeyl.WeylBoundDraft.HeckePrimeRecursion
public import LeanEval.DirichletWeyl.WeylBoundDraft.HeckePrimePowers
import Mathlib.Algebra.Order.Ring.Nat

set_option maxSynthPendingDepth 3

@[expose] public section
namespace DirichletWeylBound.HeckePrimeRecursion
variable {R : Type*} [CommRing R]
variable (q : ℕ) {a f : ℕ → R}
    (hf : ∀ p : ℕ, p.Prime → p.Coprime q → ∀ n : ℕ, 0<n → n.Coprime q →
      a p*f n=f (p*n)+(if p ∣ n then f (n/p) else 0))
    (h₁ : f 1=1)
include hf

include h₁ in
/-- Normalization identifies the first prime coefficient. -/
theorem prime_value (p : ℕ) (hp : p.Prime) (hpq : p.Coprime q) : f p=a p := by
  have hh := hf p hp hpq 1 Nat.one_pos (Nat.coprime_one_left q)
  simpa only [h₁,mul_one,Nat.mul_one,ite_eq_right hp.not_dvd_one,add_zero] using hh.symm

/-- Restriction to prime powers gives the classical unit two-term recursion. -/
theorem power_recurrence (p : ℕ) (hp : p.Prime) (hpq : p.Coprime q) (k : ℕ) :
    a p*f (p^(k+1))=f (p^(k+2))+f (p^k) := by
  have hh := hf p hp hpq (p^(k+1)) (pow_pos hp.pos _) (hpq.pow_left _)
  have hd : p ∣ p^(k+1) := dvd_pow_self p (by omega)
  have hdiv : p^(k+1)/p=p^k := by rw [pow_succ,Nat.mul_div_left _ hp.pos]
  have hmul : p*p^(k+1)=p^(k+2) := (pow_succ' p (k+1)).symm
  simpa only [ite_eq_left hd,hdiv,hmul] using hh

include h₁ in
/-- Exact product formula at every pair of powers of a good prime. -/
theorem prime_power_product (p : ℕ) (hp : p.Prime) (hpq : p.Coprime q) (r s : ℕ) :
    f (p^r)*f (p^s)=∑ i ∈ Finset.range (min r s+1), f (p^(r+s-2*i)) := by
  apply HeckePrimePowers.product (f := fun k => f (p^k)) (a := a p)
  · simpa only [pow_zero] using h₁
  · simpa only [pow_one] using prime_value q hf h₁ p hp hpq
  · exact power_recurrence q hf p hp hpq

end DirichletWeylBound.HeckePrimeRecursion
