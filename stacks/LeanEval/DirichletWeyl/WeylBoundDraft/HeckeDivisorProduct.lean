module
public import LeanEval.DirichletWeyl.WeylBoundDraft.HeckeRecursionMultiplicative
public import LeanEval.DirichletWeyl.WeylBoundDraft.HeckeRecursionPowers
public import LeanEval.DirichletWeyl.WeylBoundDraft.HeckeDivisorArithmetic
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring

set_option maxSynthPendingDepth 3

@[expose] public section
namespace DirichletWeylBound.HeckePrimeRecursion
variable {R : Type*} [CommRing R]
variable (q : ℕ) {a f : ℕ → R}
    (hf : ∀ p : ℕ, p.Prime → p.Coprime q → ∀ n : ℕ, 0<n → n.Coprime q →
      a p*f n=f (p*n)+(if p ∣ n then f (n/p) else 0))
    (h₁ : f 1=1)
include hf h₁

/-- Full divisor product at positive indices prime to the level. -/
theorem divisor_product_good (m n : ℕ) (hm : 0<m) (hn : 0<n)
    (hmq : m.Coprime q) (hnq : n.Coprime q) :
    f m*f n=∑ d ∈ (Nat.gcd m n).divisors, f (m*n/d^2) := by
  induction m using Nat.recOnPrimePow generalizing n with
  | zero => omega
  | one => simp [h₁]
  | prime_pow_mul m p e hp hpm he ih =>
    obtain ⟨b,k,hpk,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.ne_one
    have hmp : 0<m := Nat.pos_of_mul_pos_left hm
    have hkp : 0<k := Nat.pos_of_mul_pos_left hn
    have hmq' : m.Coprime q := (Nat.coprime_mul_iff_left.mp hmq).2
    have hkq : k.Coprime q := (Nat.coprime_mul_iff_left.mp hnq).2
    have hpq : p.Coprime q := Nat.Coprime.of_dvd_left
      (dvd_mul_of_dvd_left (dvd_pow_self p he.ne') m) hmq
    have hcopm : (p^e).Coprime m := (hp.coprime_pow_of_not_dvd hpm).symm
    have hcopk : (p^b).Coprime k := (hp.coprime_pow_of_not_dvd hpk).symm
    have hcopg : (p^(min e b)).Coprime (Nat.gcd m k) :=
      (hp.coprime_pow_of_not_dvd (fun h => hpm (h.trans (Nat.gcd_dvd_left m k)))).symm
    rw [multiplicative q hf h₁ (p^e) m (pow_pos hp.pos _) hmp (hpq.pow_left _) hmq' hcopm,
      multiplicative q hf h₁ (p^b) k (pow_pos hp.pos _) hkp (hpq.pow_left _) hkq hcopk]
    rw [show f (p^e)*f m*(f (p^b)*f k)=(f (p^e)*f (p^b))*(f m*f k) from by ring,
      prime_power_product q hf h₁ p hp hpq,ih k hmp hkp hmq' hkq,
      Finset.sum_mul_sum,
      HeckeDivisorArithmetic.gcd_prime_pow p hp e b m k hmp hkp hpm hpk,
      HeckeDivisorArithmetic.sum_mul hcopg,Nat.sum_divisors_prime_pow hp]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro d hd
    have hdm : d ∣ m := (Nat.dvd_of_mem_divisors hd).trans (Nat.gcd_dvd_left m k)
    have hdk : d ∣ k := (Nat.dvd_of_mem_divisors hd).trans (Nat.gcd_dvd_right m k)
    have hd2 : d^2 ∣ m*k := by simpa only [pow_two] using Nat.mul_dvd_mul hdm hdk
    have hdpos : 0<d := Nat.pos_of_mem_divisors hd
    have hquot : 0<m*k/d^2 := Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos hmp hkp) hd2) (pow_pos hdpos 2)
    have hquotq : (m*k/d^2).Coprime q := Nat.Coprime.of_dvd_left (Nat.div_dvd_of_dvd hd2) (hmq'.mul_left hkq)
    have hpquot : ¬ p ∣ m*k/d^2 := by
      intro h
      exact (hp.dvd_mul.mp (h.trans (Nat.div_dvd_of_dvd hd2))).elim hpm hpk
    rw [HeckeDivisorArithmetic.quotient_prime_pow p hp.pos e b m k i d
      (by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hi) hdm hdk]
    exact (multiplicative q hf h₁ _ _ (pow_pos hp.pos _) hquot
      (hpq.pow_left _) hquotq (hp.coprime_pow_of_not_dvd hpquot).symm).symm

/-- Extending by zero at bad indices gives the full good-divisor Hecke formula. -/
theorem divisor_product (hbad : ∀ n : ℕ, ¬ n.Coprime q → f n=0)
    (m n : ℕ) (hm : 0<m) (hn : 0<n) :
    f m*f n=∑ d ∈ (Nat.gcd m n).divisors.filter (fun d => d.Coprime q), f (m*n/d^2) := by
  classical
  by_cases hmq : m.Coprime q
  · by_cases hnq : n.Coprime q
    · rw [divisor_product_good q hf h₁ m n hm hn hmq hnq]
      congr 1
      symm
      apply Finset.filter_eq_self.mpr
      intro d hd
      exact Nat.Coprime.of_dvd_left ((Nat.dvd_of_mem_divisors hd).trans (Nat.gcd_dvd_left m n)) hmq
    · rw [hbad n hnq,mul_zero]
      symm
      apply Finset.sum_eq_zero
      intro d hd
      obtain ⟨hd,hdq⟩ := Finset.mem_filter.mp hd
      apply hbad
      apply HeckeDivisorArithmetic.quotient_bad q m n d
        ((Nat.dvd_of_mem_divisors hd).trans (Nat.gcd_dvd_left m n))
        ((Nat.dvd_of_mem_divisors hd).trans (Nat.gcd_dvd_right m n)) hdq
      exact fun h => hnq (Nat.coprime_mul_iff_left.mp h).2
  · rw [hbad m hmq,zero_mul]
    symm
    apply Finset.sum_eq_zero
    intro d hd
    obtain ⟨hd,hdq⟩ := Finset.mem_filter.mp hd
    apply hbad
    apply HeckeDivisorArithmetic.quotient_bad q m n d
      ((Nat.dvd_of_mem_divisors hd).trans (Nat.gcd_dvd_left m n))
      ((Nat.dvd_of_mem_divisors hd).trans (Nat.gcd_dvd_right m n)) hdq
    exact fun h => hmq (Nat.coprime_mul_iff_left.mp h).1

end DirichletWeylBound.HeckePrimeRecursion
