module

public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Data.Nat.Find
public import Mathlib.Tactic.Push

set_option maxSynthPendingDepth 3

/-!
# D5a: the maximality bookkeeping of the Chow trace, abstractly

`P` is the type of constant pairs `(B, τ)` preordered by "factors through up to isogeny"
(`R p q`); `dim p = dim B ≤ dim of the fibre`.  If the order is dimension-monotone, two pairs
related by `≤` with `dim q ≤ dim p` are equivalent (an isogeny of the same dimension can be
inverted up to a multiple), and any two pairs are dominated by a common sum, then a pair of maximal
dimension dominates all pairs.
-/

@[expose] public noncomputable section

namespace KLOS.Descent

/-- **Abstract maximality lemma for the Chow trace.** -/
theorem exists_top_of_dim {P : Type*} [Nonempty P] (R : P → P → Prop) (htrans : ∀ {p q r : P}, R p q → R q r → R p r) (dim : P → ℕ)
    (hbound : ∃ N, ∀ p, dim p ≤ N) (hmono : ∀ p q : P, R p q → dim p ≤ dim q)
    (hback : ∀ p q : P, R p q → dim q ≤ dim p → R q p)
    (add : P → P → P) (hl : ∀ p q, R p (add p q)) (hr : ∀ p q, R q (add p q)) :
    ∃ m : P, ∀ p, R p m := by
  classical
  have hN : ∃ n, ∀ q, dim q ≤ n := hbound
  have hspec := Nat.find_spec hN
  have hm : ∃ m : P, dim m = Nat.find hN := by
    by_contra hcon
    push Not at hcon
    rcases Nat.eq_zero_or_pos (Nat.find hN) with h0 | hpos
    · obtain ⟨q⟩ := ‹Nonempty P›
      exact hcon q (by have := hspec q; omega)
    · refine Nat.find_min hN (m := Nat.find hN - 1) (by omega) fun q => ?_
      have := hspec q
      have := hcon q
      omega
  obtain ⟨m, hmdim⟩ := hm
  have hmax : ∀ q, dim q ≤ dim m := fun q => hmdim ▸ hspec q
  refine ⟨m, fun p => ?_⟩
  have h1 : R m (add m p) := hl m p
  have h2 : R (add m p) m := hback _ _ h1 (hmax _)
  exact htrans (hr m p) h2

end KLOS.Descent

end
