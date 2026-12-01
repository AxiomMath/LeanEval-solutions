module
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.ZMod.Basic

set_option maxSynthPendingDepth 3

@[expose] public section
namespace DirichletWeylBound.FinitePeriodicSums
open Finset
variable {A : Type*} [AddCommMonoid A]

omit [AddCommMonoid A] in
lemma add_multiple (f : ℕ → A) (w : ℕ) (hf : ∀ n, f (n+w)=f n) (n k : ℕ) :
    f (n+w*k)=f n := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ,←Nat.add_assoc,hf,ih]

/-- Exact multiplicity for a finite sum over an integral number of periods. -/
lemma sum_range_multiple (f : ℕ → A) (w k : ℕ) (hf : ∀ n, f (n+w)=f n) :
    (∑ n ∈ range (w*k),f n)=k • ∑ n ∈ range w,f n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,sum_range_add,ih]
    have he : (∑ n ∈ range w,f (w*k+n))=∑ n ∈ range w,f n := by
      apply sum_congr rfl
      intro n hn
      simpa only [Nat.add_comm] using add_multiple f w hf n k
    rw [he,add_nsmul,one_nsmul]

lemma sum_zmod_val (n : ℕ) [NeZero n] (f : ℕ → A) :
    (∑ a : ZMod n,f a.val)=∑ a ∈ range n,f a := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => exact Fin.sum_univ_eq_sum_range f (n+1)

/-- Enlarging a periodic residue sum retains the exact period ratio without division. -/
lemma period_sum_identity (w q : ℕ) [NeZero w] [NeZero q] (h : w ∣ q)
    (f : ℕ → A) (hf : ∀ n,f (n+w)=f n) :
    w • (∑ a : ZMod q,f a.val)=q • (∑ a : ZMod w,f a.val) := by
  obtain ⟨k,rfl⟩ := h
  rw [sum_zmod_val,sum_zmod_val,sum_range_multiple f w k hf,smul_smul]

end DirichletWeylBound.FinitePeriodicSums
