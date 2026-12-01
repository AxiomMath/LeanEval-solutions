module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A stabiliser-chain bound for the order of a permutation group

If every element fixing `b 0, …, b (i-1)` sends `b i` into `C i`, and fixing `b 0, …, b (k-1)`
forces triviality, then `|Γ| ≤ ∏ |C i|`.
-/

public section

namespace CFSG.LeanEval.Ore.OmM2

theorem card_le_prod_chain {Γ : Type*} [Group Γ] [Finite Γ] {n : ℕ}
    (ρ : Γ →* Equiv.Perm (Fin n)) (k : ℕ) (b : ℕ → Fin n) (C : ℕ → Finset (Fin n))
    (hC : ∀ i < k, ∀ g : Γ, (∀ j < i, ρ g (b j) = b j) → ρ g (b i) ∈ C i)
    (hbase : ∀ g : Γ, (∀ j < k, ρ g (b j) = b j) → g = 1) :
    Nat.card Γ ≤ ∏ i ∈ Finset.range k, (C i).card := by
  classical
  haveI : Fintype Γ := Fintype.ofFinite Γ
  let S : ℕ → Finset Γ := fun i => Finset.univ.filter fun g => ∀ j < i, ρ g (b j) = b j
  have hS : ∀ i g, g ∈ S i ↔ ∀ j < i, ρ g (b j) = b j := by
    intro i g; simp [S]
  have key : ∀ d i, i + d = k → (S i).card ≤ ∏ j ∈ Finset.Ico i k, (C j).card := by
    intro d
    induction d with
    | zero =>
      intro i hi
      have hik : i = k := by omega
      subst hik
      rw [Finset.Ico_self, Finset.prod_empty]
      apply Finset.card_le_one.2
      intro g hg h hh
      rw [hS] at hg hh
      rw [hbase g hg, hbase h hh]
    | succ d ih =>
      intro i hi
      have hik : i < k := by omega
      have ih' := ih (i + 1) (by omega)
      rw [Finset.prod_eq_prod_Ico_succ_bot hik]
      have hfib : ∀ a ∈ C i,
          ((S i).filter fun g => ρ g (b i) = a).card ≤ (S (i + 1)).card := by
        intro a _
        rcases (Finset.filter (fun g => ρ g (b i) = a) (S i)).eq_empty_or_nonempty with he | ⟨g0, hg0⟩
        · rw [he]; exact Nat.zero_le _
        rw [Finset.mem_filter] at hg0
        apply Finset.card_le_card_of_injOn (fun g => g0⁻¹ * g)
        · intro g hg
          rw [Finset.mem_coe, Finset.mem_filter] at hg
          rw [Finset.mem_coe, hS]
          have hg1 := (hS i g).1 hg.1
          have hg2 := (hS i g0).1 hg0.1
          intro j hj
          rw [map_mul, Equiv.Perm.mul_apply]
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
          · rw [hg1 j hj, map_inv, Equiv.Perm.inv_eq_iff_eq, hg2 j hj]
          · rw [hg.2, map_inv, ← hg0.2]
            exact Equiv.symm_apply_apply _ _
        · intro g _ h _ hgh
          exact mul_left_cancel hgh
      have hmul := Finset.card_le_mul_card_image_of_maps_to (s := S i) (t := C i)
        (f := fun g => ρ g (b i)) (fun g hg => hC i hik g ((hS i g).1 hg)) (S (i + 1)).card hfib
      calc (S i).card ≤ (S (i + 1)).card * (C i).card := hmul
        _ ≤ (C i).card * ∏ j ∈ Finset.Ico (i + 1) k, (C j).card := by
          rw [mul_comm]
          exact Nat.mul_le_mul le_rfl ih'
  have h0 := key k 0 (by omega)
  rw [Finset.range_eq_Ico]
  have hS0 : (S 0).card = Nat.card Γ := by
    have : S 0 = Finset.univ := by
      ext g; simp [hS]
    rw [this, Finset.card_univ, Nat.card_eq_fintype_card]
  rw [← hS0]
  exact h0

end CFSG.LeanEval.Ore.OmM2
