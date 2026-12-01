module
public import LeanEval.DirichletWeyl.WeylBoundDraft.HeckePrimeRecursion
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Tactic.NormNum.Inv

set_option maxSynthPendingDepth 3

@[expose] public section
namespace DirichletWeylBound.HeckePrimeRecursion
variable {R : Type*} [CommRing R]

/-- Coprime multiplicativity is forced by the prime recursion and the value at one. -/
theorem multiplicative (q : ℕ) {a f : ℕ → R}
    (hf : ∀ p : ℕ, p.Prime → p.Coprime q → ∀ n : ℕ, 0 < n → n.Coprime q →
      a p*f n=f (p*n)+(if p ∣ n then f (n/p) else 0))
    (h₁ : f 1=1) (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hmq : m.Coprime q) (hnq : n.Coprime q) (hmn : m.Coprime n) :
    f (m*n)=f m*f n := by
  apply eq_of_one (q*n) (a := a) (f := fun k => f (k*n)) (g := fun k => f k*f n)
  · intro p hp hpQ k hk hkQ
    obtain ⟨hpq,hpn⟩ := Nat.coprime_mul_iff_right.mp hpQ
    have hkq := (Nat.coprime_mul_iff_right.mp hkQ).1
    have hh := hf p hp hpq (k*n) (Nat.mul_pos hk hn) (hkq.mul_left hnq)
    change a p*f (k*n)=f ((p*k)*n)+(if p ∣ k then f ((k/p)*n) else 0)
    rw [Nat.mul_assoc]
    simp only [hpn.dvd_mul_right] at hh
    by_cases hpk : p ∣ k
    · rw [ite_eq_left hpk] at hh ⊢
      have hd : k*n/p=(k/p)*n := by
        rw [Nat.mul_comm k n,Nat.mul_div_assoc n hpk,Nat.mul_comm]
      rwa [hd] at hh
    · simpa only [ite_eq_right hpk] using hh
  · intro p hp hpQ k hk hkQ
    have hh := hf p hp (Nat.coprime_mul_iff_right.mp hpQ).1 k hk
      (Nat.coprime_mul_iff_right.mp hkQ).1
    change a p*(f k*f n)=f (p*k)*f n+(if p ∣ k then f (k/p)*f n else 0)
    rw [← mul_assoc,hh,add_mul]
    split_ifs <;> simp only [zero_mul]
  · simp only [h₁,one_mul]
  · exact hm
  · exact Nat.coprime_mul_iff_right.mpr ⟨hmq,hmn⟩

end DirichletWeylBound.HeckePrimeRecursion
