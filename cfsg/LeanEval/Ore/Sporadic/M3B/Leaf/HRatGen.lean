module

public import Mathlib.GroupTheory.Sylow

/-!
# Rationality of prime-order elements from Sylow conjugacy

If `p ^ 2 ∤ |G|` then any two elements of order `p` are conjugate up to a power, and if one
element `x₀` of order `p` has a normaliser element acting as `x₀ ↦ x₀ ^ m` for `m` a primitive root,
every element of order `p` is rational.
-/

@[expose] public section

namespace CFSG.LeanEval.Ore.M3B

theorem exists_conj_mem_zpowers_of_prime {G : Type*} [Group G] [Finite G] {p : ℕ}
    [hp : Fact p.Prime] (hG : ¬ p ^ 2 ∣ Nat.card G) {a b : G} (ha : orderOf a = p)
    (hb : orderOf b = p) : ∃ g : G, ∃ j : ℤ, g * a * g⁻¹ = b ^ j := by
  have hdvd : p ∣ Nat.card G := ha ▸ orderOf_dvd_natCard a
  have hfac : (Nat.card G).factorization p = 1 := by
    have h1 : 1 ≤ (Nat.card G).factorization p :=
      (hp.out.dvd_iff_one_le_factorization Nat.card_pos.ne').1 hdvd
    by_contra h
    refine hG ?_
    have : 2 ≤ (Nat.card G).factorization p := by omega
    exact (hp.out.pow_dvd_iff_le_factorization Nat.card_pos.ne').2 this
  have hcard : ∀ c : G, orderOf c = p →
      Nat.card (Subgroup.zpowers c) = p ^ (Nat.card G).factorization p := by
    intro c hc
    rw [hfac, pow_one, Nat.card_zpowers, hc]
  let P := Sylow.ofCard (Subgroup.zpowers a) (hcard a ha)
  let Q := Sylow.ofCard (Subgroup.zpowers b) (hcard b hb)
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P Q
  refine ⟨g, ?_⟩
  have hP : (P : Subgroup G) = Subgroup.zpowers a := Sylow.coe_ofCard _ _
  have hQ : (Q : Subgroup G) = Subgroup.zpowers b := Sylow.coe_ofCard _ _
  have hmem : g * a * g⁻¹ ∈ ((g • P : Sylow p G) : Set G) := by
    rw [Sylow.coe_smul]
    exact ⟨a, show a ∈ (P : Subgroup G) from hP ▸ Subgroup.mem_zpowers a, by simp⟩
  rw [hg, SetLike.mem_coe] at hmem
  have hmem' : g * a * g⁻¹ ∈ (Q : Subgroup G) := hmem
  rw [hQ] at hmem'
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 hmem'
  exact ⟨j, hj.symm⟩

/-- Primitive-root normaliser element ⇒ every element of order `p` is rational. -/
theorem rational_of_sylow {G : Type*} [Group G] [Finite G] {p : ℕ}
    [hp : Fact p.Prime] (hG : ¬ p ^ 2 ∣ Nat.card G) {x₀ n : G} (hx₀ : orderOf x₀ = p) {m : ℤ}
    (hn : n * x₀ * n⁻¹ = x₀ ^ m)
    (hm : ∀ k : ℤ, ¬ (p : ℤ) ∣ k → ∃ j : ℕ, (p : ℤ) ∣ m ^ j - k)
    {x : G} (hx : orderOf x = p) (k : ℤ) (hk : ¬ (p : ℤ) ∣ k) :
    ∃ c : G, c * x * c⁻¹ = x ^ k := by
  obtain ⟨g, a, ha⟩ := exists_conj_mem_zpowers_of_prime hG hx hx₀
  obtain ⟨j, hj⟩ := hm k hk
  have hnj : ∀ j : ℕ, n ^ j * x₀ * (n ^ j)⁻¹ = x₀ ^ (m ^ j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have : n ^ (j + 1) * x₀ * (n ^ (j + 1))⁻¹ = n * (n ^ j * x₀ * (n ^ j)⁻¹) * n⁻¹ := by
        group
      rw [this, ih, ← conj_zpow, hn, ← zpow_mul, pow_succ']
  have hord : x₀ ^ (a * (m ^ j - k)) = 1 := by
    rw [← orderOf_dvd_iff_zpow_eq_one, hx₀]
    exact Dvd.dvd.mul_left hj a
  refine ⟨g⁻¹ * n ^ j * g, ?_⟩
  have h1 : g⁻¹ * n ^ j * g * x * (g⁻¹ * n ^ j * g)⁻¹ = g⁻¹ * (n ^ j * (g * x * g⁻¹) * (n ^ j)⁻¹) * g := by
    group
  rw [h1, ha, ← conj_zpow, hnj, ← zpow_mul]
  have h2 : x ^ k = g⁻¹ * (g * x * g⁻¹) ^ k * g := by
    rw [conj_zpow]; group
  rw [h2, ha, ← zpow_mul]
  congr 2
  have : x₀ ^ (a * m ^ j) = x₀ ^ (a * k) := by
    rw [← mul_inv_eq_one, ← zpow_neg, ← zpow_add]
    convert hord using 2; ring
  rw [mul_comm (m ^ j) a, this]

end CFSG.LeanEval.Ore.M3B
