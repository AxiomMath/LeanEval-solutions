module
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Tactic.NormNum.Ineq

set_option maxSynthPendingDepth 3

@[expose] public section
namespace DirichletWeylBound.HeckePrimeRecursion
variable {R : Type*} [CommRing R]

/-- Values at one and the genuine good-prime recurrences determine all positive good indices. -/
theorem eq_of_one (q : ℕ) {a f g : ℕ → R}
    (hf : ∀ p : ℕ, p.Prime → p.Coprime q → ∀ n : ℕ, 0 < n → n.Coprime q →
      a p*f n=f (p*n)+(if p ∣ n then f (n/p) else 0))
    (hg : ∀ p : ℕ, p.Prime → p.Coprime q → ∀ n : ℕ, 0 < n → n.Coprime q →
      a p*g n=g (p*n)+(if p ∣ n then g (n/p) else 0))
    (h₁ : f 1=g 1) (n : ℕ) (hn : 0 < n) (hnq : n.Coprime q) : f n=g n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn1 : n=1
    · simpa only [hn1] using h₁
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hn1
    have hpn : p*(n/p)=n := Nat.mul_div_cancel' hpd
    have hmpos : 0 < n/p := Nat.div_pos (Nat.le_of_dvd hn hpd) hp.pos
    have hmlt : n/p<n := Nat.div_lt_self hn hp.one_lt
    have hmq : (n/p).Coprime q := Nat.Coprime.of_dvd_left (Nat.div_dvd_of_dvd hpd) hnq
    have hpq : p.Coprime q := Nat.Coprime.of_dvd_left hpd hnq
    have he := ih (n/p) hmlt hmpos hmq
    have ht : (if p ∣ n/p then f (n/p/p) else 0)=(if p ∣ n/p then g (n/p/p) else 0) := by
      split_ifs with hd
      · exact ih (n/p/p) ((Nat.div_le_self _ _).trans_lt hmlt)
          (Nat.div_pos (Nat.le_of_dvd hmpos hd) hp.pos)
          (Nat.Coprime.of_dvd_left (Nat.div_dvd_of_dvd hd) hmq)
      · rfl
    have hF := hf p hp hpq (n/p) hmpos hmq
    have hG := hg p hp hpq (n/p) hmpos hmq
    rw [hpn,he,ht] at hF
    rw [hpn] at hG
    exact add_right_cancel (hF.symm.trans hG)

/-- Vanishing at one forces vanishing at every positive good index. -/
theorem zero_of_one (q : ℕ) {a f : ℕ → R}
    (hf : ∀ p : ℕ, p.Prime → p.Coprime q → ∀ n : ℕ, 0 < n → n.Coprime q →
      a p*f n=f (p*n)+(if p ∣ n then f (n/p) else 0))
    (h₁ : f 1=0) (n : ℕ) (hn : 0 < n) (hnq : n.Coprime q) : f n=0 :=
  eq_of_one q (g := fun _ => 0) hf (fun p _ _ n _ _ => by simp) h₁ n hn hnq

end DirichletWeylBound.HeckePrimeRecursion
