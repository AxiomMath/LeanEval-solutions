module

public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic.Tauto
public import Mathlib.Tactic.NormNum

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.GcdFrequencySum

open Finset

theorem gcd_divisors_eq {q : ℕ} (hq : q ≠ 0) (m : ℕ) :
    (m.gcd q).divisors = q.divisors.filter (fun d => d ∣ m) := by
  ext d
  simp only [Nat.mem_divisors,mem_filter,Nat.dvd_gcd_iff]
  have hg : m.gcd q ≠ 0 := Nat.gcd_ne_zero_right hq
  tauto

/-- Exact divisor expansion of the gcd average over strictly positive frequencies. -/
theorem sum_gcd_positive (q M : ℕ) (hq : q ≠ 0) :
    (∑ m ∈ Ioc 0 M, m.gcd q) = ∑ d ∈ q.divisors, d.totient * (M/d) := by
  calc
    _ = ∑ m ∈ Ioc 0 M, ∑ d ∈ q.divisors, if d ∣ m then d.totient else 0 := by
      apply sum_congr rfl
      intro m _
      rw [← Nat.sum_totient (m.gcd q),gcd_divisors_eq hq, sum_filter]
    _ = ∑ d ∈ q.divisors, ∑ m ∈ Ioc 0 M, if d ∣ m then d.totient else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro d _
      rw [← sum_filter,sum_const,Nat.Ioc_filter_dvd_card_eq_div]
      simp [mul_comm]

theorem sum_gcd_positive_le (q M : ℕ) (hq : q ≠ 0) :
    (∑ m ∈ Ioc 0 M, m.gcd q) ≤ M*q.divisors.card := by
  rw [sum_gcd_positive q M hq]
  calc
    _ ≤ ∑ _d ∈ q.divisors, M := by
      apply sum_le_sum
      intro d _
      exact (Nat.mul_le_mul_right _ (Nat.totient_le d)).trans (Nat.mul_div_le M d)
    _ = _ := by simp [mul_comm]

/-- An exact signed frequency box, retaining the zero frequency separately. -/
def signedBox (M : ℕ) : Finset ℤ :=
  insert 0 (((Ioc 0 M).image (fun m : ℕ => (m : ℤ))) ∪
    ((Ioc 0 M).image (fun m : ℕ => -(m : ℤ))))

theorem mem_signedBox (M : ℕ) (m : ℤ) : m ∈ signedBox M ↔ |m| ≤ M := by
  simp only [signedBox,mem_insert,mem_union,mem_image,mem_Ioc]
  constructor
  · rintro (rfl | ⟨n,hn,rfl⟩ | ⟨n,hn,rfl⟩) <;> simp <;> omega
  · intro hm
    have habs := abs_le.mp hm
    by_cases hz : m = 0
    · exact Or.inl hz
    · right
      by_cases hp : 0 ≤ m
      · left
        refine ⟨m.toNat,?_,by omega⟩
        have he : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hp
        constructor <;> omega
      · right
        refine ⟨(-m).toNat,?_,by omega⟩
        have he : ((-m).toNat : ℤ) = -m := Int.toNat_of_nonneg (by omega)
        constructor <;> omega

theorem signedBox_eq_Icc (M : ℕ) : signedBox M = Icc (-(M:ℤ)) M := by
  ext m
  rw [mem_signedBox,mem_Icc,abs_le]

/-- Uniform signed gcd average; the q term is the exact cost of frequency zero. -/
theorem sum_gcd_signed_le (q M : ℕ) (hq : q ≠ 0) :
    (∑ m ∈ signedBox M, m.natAbs.gcd q) ≤ q + 2*M*q.divisors.card := by
  have hcast : (∑ m ∈ (Ioc 0 M).image (fun n : ℕ => (n : ℤ)), m.natAbs.gcd q) =
      ∑ m ∈ Ioc 0 M, m.gcd q := by
    rw [sum_image]
    · simp
    · intro a _ b _ h; dsimp at h; exact_mod_cast h
  have hneg : (∑ m ∈ (Ioc 0 M).image (fun n : ℕ => -(n : ℤ)), m.natAbs.gcd q) =
      ∑ m ∈ Ioc 0 M, m.gcd q := by
    rw [sum_image]
    · simp
    · intro a _ b _ h; have := neg_injective h; exact_mod_cast this
  have hz : (0:ℤ) ∉ (Ioc 0 M).image (fun n : ℕ => (n : ℤ)) ∪
      (Ioc 0 M).image (fun n : ℕ => -(n : ℤ)) := by simp
  rw [signedBox,sum_insert hz]
  simp only [Int.natAbs_zero,Nat.gcd_zero_left]
  have hd : Disjoint ((Ioc 0 M).image (fun n : ℕ => (n : ℤ)))
      ((Ioc 0 M).image (fun n : ℕ => -(n : ℤ))) := by
    apply disjoint_left.mpr
    intro m hm hn
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hm
    obtain ⟨b,hb,he⟩ := mem_image.mp hn
    have ha0 := (mem_Ioc.mp ha).1
    have hb0 := (mem_Ioc.mp hb).1
    omega
  rw [sum_union hd,hcast,hneg]
  have hb := sum_gcd_positive_le q M hq
  rw [mul_assoc]
  omega

end DirichletWeylBound.GcdFrequencySum
