module

public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.Perm.Cycle.Type

/-! # Involutions in `Perm α` (helper for node `pw-alt`)

* an involution is determined up to conjugacy by the size of its support;
* every permutation is a product of two involutions. -/

public section

namespace NikolovSegal.PowerWidth

open Equiv Equiv.Perm

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem cycleType_of_mul_self {τ : Perm α} (h : τ * τ = 1) :
    ∃ c : ℕ, τ.cycleType = Multiset.replicate c 2 ∧ τ.support.card = 2 * c := by
  have hord : orderOf τ ∣ 2 := orderOf_dvd_of_pow_eq_one (by rw [sq]; exact h)
  have hall : ∀ n ∈ τ.cycleType, n = 2 := fun n hn =>
    le_antisymm (Nat.le_of_dvd two_pos ((dvd_of_mem_cycleType hn).trans hord))
      (two_le_of_mem_cycleType hn)
  refine ⟨Multiset.card τ.cycleType, Multiset.eq_replicate_of_mem hall, ?_⟩
  rw [← sum_cycleType, Multiset.eq_replicate_of_mem hall, Multiset.sum_replicate]
  simp [mul_comm]

theorem isConj_of_mul_self {τ τ' : Perm α} (h : τ * τ = 1) (h' : τ' * τ' = 1)
    (hc : τ.support.card = τ'.support.card) : IsConj τ τ' := by
  obtain ⟨c, hc1, hc2⟩ := cycleType_of_mul_self h
  obtain ⟨c', hc1', hc2'⟩ := cycleType_of_mul_self h'
  rw [isConj_iff_cycleType_eq, hc1, hc1']
  have : c = c' := by omega
  rw [this]

theorem sign_eq_one_iff_of_mul_self {τ : Perm α} (h : τ * τ = 1) :
    sign τ = 1 ↔ 4 ∣ τ.support.card := by
  obtain ⟨c, hc1, hc2⟩ := cycleType_of_mul_self h
  rw [sign_of_cycleType, hc1, Multiset.sum_replicate, Multiset.card_replicate, hc2]
  rw [neg_one_pow_eq_one_iff_even (by decide)]
  simp only [smul_eq_mul, Nat.even_iff]
  omega

/-- An involution with prescribed support (of even size). -/
theorem exists_involution_support (W : Finset α) (k : ℕ) (hW : W.card = 2 * k) :
    ∃ ρ : Perm α, ρ * ρ = 1 ∧ ρ.support = W := by
  classical
  have e : ↥W ≃ Fin 2 × Fin k :=
    (Fintype.equivFinOfCardEq (by simp [hW])).trans (finProdFinEquiv.symm.trans (Equiv.refl _))
  let g : Perm (Fin 2 × Fin k) := Equiv.prodCongr (Equiv.swap 0 1) (Equiv.refl _)
  let f : ↥W ≃ Subtype (· ∈ W) := Equiv.refl _
  let g' : Perm ↥W := e.permCongr.symm g
  have hg : ∀ x, g (g x) = x := by
    rintro ⟨a, b⟩
    fin_cases a <;> simp [g]
  have hg' : ∀ x, g' (g' x) = x := fun x => by simp [g', hg]
  have hg'' : ∀ x, g' x ≠ x := by
    intro x hx
    have : g (e x) = e x := by simpa [g'] using congrArg e hx
    generalize e x = p at this
    obtain ⟨a, b⟩ := p
    revert this
    fin_cases a <;> simp [g]
  refine ⟨g'.extendDomain f, ?_, ?_⟩
  · rw [Perm.extendDomain_mul]
    convert Perm.extendDomain_one f
    ext x; simpa using hg' x
  · have hs : g'.support = Finset.univ :=
      Finset.eq_univ_of_forall fun y => by simpa using hg'' y
    ext x
    rw [Perm.support_extend_domain, hs]
    simp [f]

theorem zpow_apply_neg_eq (σ : Perm α) (b : α) (i k : ℤ) (h : (σ ^ i) b = (σ ^ k) b) :
    (σ ^ (-i)) b = (σ ^ (-k)) b := by
  have := congrArg (σ ^ (-i - k)) h
  rw [← mul_apply, ← zpow_add, ← mul_apply, ← zpow_add] at this
  have e1 : -i - k + i = -k := by ring
  have e2 : -i - k + k = -i := by ring
  rw [e1, e2] at this
  exact this.symm

/-- Every permutation is a product of two involutions. -/
theorem exists_two_involutions (σ : Perm α) :
    ∃ a b : Perm α, a * a = 1 ∧ b * b = 1 ∧ σ = a * b := by
  classical
  let S := SameCycle.setoid σ
  let rep : α → α := fun y => Quotient.out (Quotient.mk S y)
  have rep_sc : ∀ y, σ.SameCycle (rep y) y := fun y => by
    have : Quotient.out (Quotient.mk S y) ≈ y := Quotient.mk_out y
    exact this
  have rep_eq : ∀ y z, σ.SameCycle y z → rep y = rep z := fun y z h => by
    simp only [rep]; congr 1; exact Quotient.sound h
  have hex : ∀ y, ∃ i : ℤ, (σ ^ i) (rep y) = y := fun y => rep_sc y
  let r : α → α := fun y => (σ ^ (-(Classical.choose (hex y)))) (rep y)
  have wd : ∀ y (i : ℤ), (σ ^ i) (rep y) = y → r y = (σ ^ (-i)) (rep y) := by
    intro y i hi
    exact zpow_apply_neg_eq σ (rep y) _ _ ((Classical.choose_spec (hex y)).trans hi.symm)
  have rσ : ∀ y, r (σ y) = σ⁻¹ (r y) := by
    intro y
    obtain ⟨k, hk⟩ := hex y
    have hrep : rep (σ y) = rep y := rep_eq _ _ (SameCycle.refl σ y).apply_right.symm
    have h1 : (σ ^ (1 + k)) (rep (σ y)) = σ y := by
      rw [hrep, zpow_one_add, mul_apply, hk]
    rw [wd (σ y) _ h1, wd y _ hk, hrep, ← mul_apply, ← zpow_neg_one, ← zpow_add]
    congr 2; ring
  have rr : ∀ y, r (r y) = y := by
    intro y
    obtain ⟨k, hk⟩ := hex y
    have hr : rep (r y) = rep y := by
      have h2 : σ.SameCycle (rep y) (r y) := ⟨-k, (wd y k hk).symm⟩
      rw [← rep_eq _ _ h2, rep_eq _ _ (rep_sc y)]
    have h3 : (σ ^ (-k)) (rep (r y)) = r y := by rw [hr, wd y k hk]
    rw [wd (r y) _ h3, hr, neg_neg, hk]
  have hr2 : Function.Involutive r := rr
  refine ⟨σ * hr2.toPerm, hr2.toPerm, ?_, ?_, ?_⟩
  · ext y
    simp [Function.Involutive.coe_toPerm, rσ, rr]
  · ext y
    simp [Function.Involutive.coe_toPerm, rr]
  · ext y
    simp [Function.Involutive.coe_toPerm, rr]

end NikolovSegal.PowerWidth
