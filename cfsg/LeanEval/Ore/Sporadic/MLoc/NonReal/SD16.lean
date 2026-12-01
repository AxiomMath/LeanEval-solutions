module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases
public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# The semidihedral group of order 16 inside a group

`x` of order 8, `W² = 1`, `W x W⁻¹ = x³`: the subgroup `sd16 x W = {x^i, x^i W}` has order 16 and its elements
of order 8 are exactly the odd powers of `x`.
-/

public section

namespace CFSG.LeanEval.Ore.M.NonReal

variable {G : Type*} [Group G]

section
variable (x W : G)

@[expose] def sd16Set : Set G := {z | ∃ i : ℕ, z = x ^ i ∨ z = x ^ i * W}

variable {x W}

theorem sd16_Wpow (hW : W * x * W⁻¹ = x ^ 3) (j : ℕ) : W * x ^ j = x ^ (3 * j) * W := by
  have h : W * x ^ j * W⁻¹ = x ^ (3 * j) := by
    rw [← conj_pow, hW, ← pow_mul, mul_comm]
  rw [mul_inv_eq_iff_eq_mul] at h
  exact h

@[expose] def sd16 (hx : orderOf x = 8) (hW2 : W ^ 2 = 1) (hW : W * x * W⁻¹ = x ^ 3) : Subgroup G where
  carrier := sd16Set x W
  one_mem' := ⟨0, Or.inl (by simp)⟩
  mul_mem' := by
    rintro a b ⟨i, rfl | rfl⟩ ⟨j, rfl | rfl⟩
    · exact ⟨i + j, Or.inl (pow_add _ _ _).symm⟩
    · exact ⟨i + j, Or.inr (by rw [pow_add, mul_assoc])⟩
    · exact ⟨i + 3 * j, Or.inr (by rw [mul_assoc, sd16_Wpow hW, pow_add, mul_assoc])⟩
    · refine ⟨i + 3 * j, Or.inl ?_⟩
      have hW2' : W * W = 1 := by rw [← sq]; exact hW2
      calc x ^ i * W * (x ^ j * W) = x ^ i * (W * x ^ j) * W := by simp only [mul_assoc]
        _ = x ^ i * (x ^ (3 * j) * W) * W := by rw [sd16_Wpow hW]
        _ = x ^ (i + 3 * j) * (W * W) := by rw [pow_add]; simp only [mul_assoc]
        _ = x ^ (i + 3 * j) := by rw [hW2', mul_one]
  inv_mem' := by
    have hx8 : x ^ 8 = 1 := hx ▸ pow_orderOf_eq_one x
    have hW2' : W * W = 1 := by rw [← sq]; exact hW2
    rintro a ⟨i, rfl | rfl⟩
    · refine ⟨7 * i, Or.inl ?_⟩
      rw [inv_eq_iff_mul_eq_one, ← pow_add, show i + 7 * i = 8 * i by ring, pow_mul, hx8, one_pow]
    · refine ⟨3 * (7 * i), Or.inr ?_⟩
      have h1 : (x ^ i)⁻¹ = x ^ (7 * i) := by
        rw [inv_eq_iff_mul_eq_one, ← pow_add, show i + 7 * i = 8 * i by ring, pow_mul, hx8, one_pow]
      have hWi : W⁻¹ = W := inv_eq_of_mul_eq_one_right hW2'
      rw [mul_inv_rev, h1, hWi, sd16_Wpow hW]

theorem mem_sd16 (hx : orderOf x = 8) (hW2 : W ^ 2 = 1) (hW : W * x * W⁻¹ = x ^ 3) (z : G) :
    z ∈ sd16 hx hW2 hW ↔ ∃ i : ℕ, z = x ^ i ∨ z = x ^ i * W := Iff.rfl

theorem sd16_order8 (hx : orderOf x = 8) (hW2 : W ^ 2 = 1) (hW : W * x * W⁻¹ = x ^ 3) {z : G}
    (hz : z ∈ sd16 hx hW2 hW) (hz8 : orderOf z = 8) : ∃ i : ℕ, i % 2 = 1 ∧ z = x ^ i := by
  have hx8 : x ^ 8 = 1 := hx ▸ pow_orderOf_eq_one x
  have hW2' : W * W = 1 := by rw [← sq]; exact hW2
  obtain ⟨i, rfl | rfl⟩ := hz
  · refine ⟨i, ?_, rfl⟩
    by_contra hodd
    have h4 : (x ^ i) ^ 4 = 1 := by
      have : i = 2 * (i / 2) := by omega
      rw [← pow_mul, show i * 4 = 8 * (i / 2) by omega, pow_mul, hx8, one_pow]
    have := orderOf_dvd_of_pow_eq_one h4
    rw [hz8] at this
    omega
  · exfalso
    have h2 : (x ^ i * W) ^ 2 = x ^ (4 * i) := by
      rw [sq]
      calc x ^ i * W * (x ^ i * W) = x ^ i * (W * x ^ i) * W := by simp only [mul_assoc]
        _ = x ^ i * (x ^ (3 * i) * W) * W := by rw [sd16_Wpow hW]
        _ = x ^ (i + 3 * i) * (W * W) := by rw [pow_add]; simp only [mul_assoc]
        _ = x ^ (4 * i) := by rw [hW2', mul_one]; ring_nf
    have h4 : (x ^ i * W) ^ 4 = 1 := by
      rw [show 4 = 2 * 2 by rfl, pow_mul, h2, ← pow_mul, show 4 * i * 2 = 8 * i by ring, pow_mul,
        hx8, one_pow]
    have := orderOf_dvd_of_pow_eq_one h4
    rw [hz8] at this
    omega

theorem sd16_card [Finite G] (hx : orderOf x = 8) (hW2 : W ^ 2 = 1) (hW : W * x * W⁻¹ = x ^ 3) :
    Nat.card (sd16 hx hW2 hW) = 16 := by
  set T := sd16 hx hW2 hW with hT
  have hxT : x ∈ T := ⟨1, Or.inl (by simp)⟩
  have hWT : W ∈ T := ⟨0, Or.inr (by simp)⟩
  -- upper bound
  have hle : Nat.card T ≤ 16 := by
    have memf : ∀ (a : Fin 2) (b : ℕ), x ^ b * W ^ (a : ℕ) ∈ T := by
      intro a b
      fin_cases a
      · exact ⟨b, Or.inl (by simp)⟩
      · exact ⟨b, Or.inr (by simp)⟩
    let f : Fin 2 × Fin 8 → T := fun a => ⟨x ^ (a.2 : ℕ) * W ^ (a.1 : ℕ), memf _ _⟩
    have hf : Function.Surjective f := by
      rintro ⟨z, i, rfl | rfl⟩
      · refine ⟨(0, ⟨i % 8, Nat.mod_lt _ (by norm_num)⟩), Subtype.ext ?_⟩
        show x ^ (i % 8) * W ^ 0 = x ^ i
        rw [pow_zero, mul_one, ← hx, pow_mod_orderOf]
      · refine ⟨(1, ⟨i % 8, Nat.mod_lt _ (by norm_num)⟩), Subtype.ext ?_⟩
        show x ^ (i % 8) * W ^ 1 = x ^ i * W
        rw [pow_one, ← hx, pow_mod_orderOf]
    have := Nat.card_le_card_of_surjective f hf
    simpa [Nat.card_prod] using this
  -- lower bound: zpowers x < T
  have hK : Nat.card (Subgroup.zpowers x) = 8 := by rw [Nat.card_zpowers, hx]
  have hKT : Subgroup.zpowers x ≤ T := by rw [Subgroup.zpowers_le]; exact hxT
  have hWK : W ∉ Subgroup.zpowers x := by
    intro h
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 h
    have hc : W * x * W⁻¹ = x := by
      rw [← hk]
      group
    rw [hW] at hc
    have : x ^ 2 = 1 := by
      have h2 : x ^ 3 = x ^ 1 := by rw [pow_one]; exact hc
      have := (pow_eq_pow_iff_modEq.1 h2)
      rw [hx] at this
      have h3 := (Nat.modEq_iff_dvd' (by norm_num)).1 this.symm
      exact orderOf_dvd_iff_pow_eq_one.1 (by rw [hx]; simpa using h3)
    have := orderOf_dvd_of_pow_eq_one this
    rw [hx] at this
    omega
  have hdvd : 8 ∣ Nat.card T := hK ▸ Subgroup.card_dvd_of_le hKT
  have hne : Nat.card T ≠ 8 := by
    intro h8
    have := Subgroup.eq_of_le_of_card_ge hKT (by rw [hK, h8])
    exact hWK (this ▸ hWT)
  have hpos : 0 < Nat.card T := Nat.card_pos
  omega

end

end CFSG.LeanEval.Ore.M.NonReal
