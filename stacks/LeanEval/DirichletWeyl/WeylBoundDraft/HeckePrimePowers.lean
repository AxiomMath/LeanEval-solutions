module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.LinearCombination

set_option maxSynthPendingDepth 3

@[expose] public section
namespace DirichletWeylBound.HeckePrimePowers
variable {R : Type*} [CommRing R]

/-- The two-term recursion yields the elementary product telescoping identity. -/
theorem product_step {f : ℕ → R} {a : R} (h₀ : f 0=1) (h₁ : f 1=a)
    (hf : ∀ k : ℕ, a*f (k+1)=f (k+2)+f k) (r s : ℕ) :
    f (r+1)*f (s+1)=f (r+s+2)+f r*f s := by
  induction r generalizing s with
  | zero => simpa only [Nat.zero_add,h₀,h₁,one_mul] using hf s
  | succ r ih =>
    have hidx : r+1+s+2=r+(s+1)+2 := by omega
    change f (r+2)*f (s+1)=f (r+1+s+2)+f (r+1)*f s
    rw [hidx]
    linear_combination -(f (s+1))*(hf r)+(f (r+1))*(hf s)+ih (s+1)

/-- Exact product of two prime-power recursion values. -/
theorem product_le {f : ℕ → R} {a : R} (h₀ : f 0=1) (h₁ : f 1=a)
    (hf : ∀ k : ℕ, a*f (k+1)=f (k+2)+f k) (r s : ℕ) (hrs : r ≤ s) :
    f r*f s=∑ i ∈ Finset.range (r+1), f (r+s-2*i) := by
  induction r generalizing s with
  | zero => simp [h₀]
  | succ r ih =>
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s≠0)
    rw [product_step h₀ h₁ hf,ih s (by omega)]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [mul_zero,Nat.sub_zero,Nat.succ_eq_add_one]
    have hidx : r+1+(s+1)=r+s+2 := by omega
    rw [hidx]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    congr 1
    omega

/-- Symmetric exact prime-power product, including both orderings of the exponents. -/
theorem product {f : ℕ → R} {a : R} (h₀ : f 0=1) (h₁ : f 1=a)
    (hf : ∀ k : ℕ, a*f (k+1)=f (k+2)+f k) (r s : ℕ) :
    f r*f s=∑ i ∈ Finset.range (min r s+1), f (r+s-2*i) := by
  rcases le_total r s with h | h
  · simpa only [min_eq_left h] using product_le h₀ h₁ hf r s h
  · simpa only [min_eq_right h,Nat.add_comm s r,mul_comm] using product_le h₀ h₁ hf s r h

end DirichletWeylBound.HeckePrimePowers
