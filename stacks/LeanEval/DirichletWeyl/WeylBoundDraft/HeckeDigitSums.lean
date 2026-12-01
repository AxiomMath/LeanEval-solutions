module
public import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Fin.Basic

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.HeckeDigitSums
open scoped BigOperators

lemma val_finEquiv (n : ℕ) [NeZero n] (a : Fin n) : (ZMod.finEquiv n a).val=a.val := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => rfl

/-- Reversing the order of the base-p and base-l digit expansions permutes the same integer interval. -/
lemma sum_swap (p l : ℕ) [NeZero p] [NeZero l] {A : Type*} [AddCommMonoid A] (f : ℕ → A) :
    (∑ b : ZMod p, ∑ c : ZMod l, f (b.val+p*c.val)) =
      ∑ c : ZMod l, ∑ b : ZMod p, f (c.val+l*b.val) := by
  have h (n m : ℕ) [NeZero n] [NeZero m] :
      (∑ b : ZMod n, ∑ c : ZMod m, f (b.val+n*c.val)) = ∑ k : Fin (m*n), f k.val := by
    have hz (r : ℕ) [NeZero r] (g : ℕ → A) :
        (∑ b : ZMod r, g b.val)=∑ b : Fin r, g b.val := by
      have he := (ZMod.finEquiv r).toEquiv.sum_comp (fun b : ZMod r => g b.val)
      change (∑ b : Fin r, g (ZMod.finEquiv r b).val)=_ at he
      simpa only [val_finEquiv] using he.symm
    rw [hz n (fun b => ∑ c : ZMod m, f (b+n*c.val))]
    calc
      _ = ∑ b : Fin n, ∑ c : Fin m, f (b.val+n*c.val) := by
        apply Finset.sum_congr rfl
        intro b _
        exact hz m (fun c => f (b.val+n*c))
      _ = _ := by
        rw [Finset.sum_comm,← Fintype.sum_prod_type (fun x : Fin m × Fin n => f (x.2.val+n*x.1.val))]
        exact finProdFinEquiv.sum_comp (fun k : Fin (m*n) => f k.val)
  rw [h p l,h l p]
  simpa using Equiv.sum_comp (finCongr (Nat.mul_comm l p)) (fun k : Fin (p*l) => f k.val)

end DirichletWeylBound.HeckeDigitSums
