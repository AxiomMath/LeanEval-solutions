module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Algebra.Group.Pi.Units

/-!
# Choosing the regular torus element
-/

public section

namespace CFSG.LeanEval.Ore

/-- A set of `n` distinct numbers in `[0,n]` with even sum (`n ≥ 2`). -/
theorem exists_even_sum_finset (n : ℕ) (hn : 2 ≤ n) :
    ∃ S : Finset ℕ, S ⊆ Finset.range (n + 1) ∧ S.card = n ∧ (∑ x ∈ S, x) % 2 = 0 := by
  set s := ∑ x ∈ Finset.range (n + 1), x with hs
  by_cases h : s % 2 = 0
  · refine ⟨(Finset.range (n + 1)).erase (0 : ℕ), Finset.erase_subset _ _, ?_, ?_⟩
    · rw [Finset.card_erase_of_mem (by simp)]; simp
    · rw [Finset.sum_erase (Finset.range (n + 1)) (f := fun x : ℕ => x) (a := 0) rfl]; exact h
  · refine ⟨(Finset.range (n + 1)).erase (1 : ℕ), Finset.erase_subset _ _, ?_, ?_⟩
    · rw [Finset.card_erase_of_mem (by simp; omega)]; simp
    · have := Finset.add_sum_erase (Finset.range (n + 1)) (fun x => x) (a := 1) (by simp; omega)
      omega

/-- **Regular torus.** In a finite field with `2n+1 ≤ |K|` there are `t₁,…,tₙ` with all
`tᵢ ≠ tⱼ^{±1}` (`i ≠ j`) and `∏ tᵢ` a square. -/
theorem exists_regular_torus (n : ℕ) (hn : 2 ≤ n) (K : Type) [Field K] [Finite K]
    (hq : 2 * n + 1 ≤ Nat.card K) :
    ∃ t : Fin n → Kˣ, (∀ i j, i ≠ j → t i ≠ t j ∧ t i ≠ (t j)⁻¹) ∧ IsSquare (∏ i, t i) := by
  obtain ⟨S, hSsub, hScard, hSsum⟩ := exists_even_sum_finset n hn
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hN : orderOf g = Nat.card K - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units]
  let e : S ≃ Fin n := Finset.equivFinOfCardEq hScard
  let k : Fin n → ℕ := fun i => (e.symm i : ℕ)
  have hk_le : ∀ i, k i ≤ n := fun i => by
    have := hSsub (e.symm i).2
    simp at this; omega
  have hk_inj : ∀ i j, k i = k j → i = j := fun i j h =>
    e.symm.injective (Subtype.ext h)
  have hksum : ∑ i, k i = ∑ x ∈ S, x := by
    have := Equiv.sum_comp e.symm (fun x : S => (x : ℕ))
    rw [Finset.sum_coe_sort S (fun x => x)] at this
    exact this
  refine ⟨fun i => g ^ k i, ?_, ?_⟩
  · intro i j hij
    have hkij : k i ≠ k j := fun h => hij (hk_inj i j h)
    have hi := hk_le i
    have hj := hk_le j
    constructor
    · intro h
      have h' := (pow_eq_pow_iff_modEq).1 h
      rw [hN] at h'
      unfold Nat.ModEq at h'
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h'
      exact hkij h'
    · intro h
      simp only at h
      have h1 : g ^ (k i + k j) = 1 := by
        rw [pow_add]; exact (mul_eq_one_iff_eq_inv.2 h)
      have h2 := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one h1)
      rw [hN] at h2
      omega
  · rw [Finset.prod_pow_eq_pow_sum, hksum]
    obtain ⟨m, hm⟩ : ∃ m, ∑ x ∈ S, x = m + m := ⟨(∑ x ∈ S, x) / 2, by omega⟩
    rw [hm, pow_add]
    exact ⟨g ^ m, rfl⟩

end CFSG.LeanEval.Ore
