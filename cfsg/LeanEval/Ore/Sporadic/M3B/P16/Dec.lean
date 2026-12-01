module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Group

/-!
# `C(a) = ⟨a⟩ × K` from a counting bound

If `a` has order 5, `K ≤ C(a)`, `a ∉ K` and `|C(a)| ≤ 5 |K|`, every element of `C(a)` is `a^i k`.
-/

public section

namespace CFSG.LeanEval.Ore.M3B

variable {G : Type*} [Group G]

theorem hdec_of_card [Finite G] {a : G} {K : Subgroup G} (ha : orderOf a = 5) (haK : a ∉ K)
    (hKc : K ≤ Subgroup.centralizer {a})
    (hcard : Nat.card ↥(Subgroup.centralizer {a}) ≤ 5 * Nat.card ↥K) :
    ∀ g ∈ Subgroup.centralizer {a}, ∃ i : ℕ, ∃ k ∈ K, g = a ^ i * k := by
  have hcomm : ∀ k ∈ K, a * k = k * a := fun k hk =>
    (Subgroup.mem_centralizer_singleton_iff.mp (hKc hk)).symm
  have hpc : ∀ i : ℕ, a ^ i ∈ Subgroup.centralizer {a} := fun i =>
    Subgroup.mem_centralizer_singleton_iff.mpr ((Commute.refl a).pow_left i).eq
  -- `⟨a⟩ ∩ K = 1`
  have hS : Subgroup.zpowers a ⊓ K = ⊥ := by
    have h5 : Nat.card ↥(Subgroup.zpowers a) = 5 := by rw [Nat.card_zpowers, ha]
    have hd : Nat.card ↥(Subgroup.zpowers a ⊓ K) ∣ 5 := h5 ▸ Subgroup.card_dvd_of_le inf_le_left
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 5)).mp hd with h | h
    · exact (Subgroup.card_eq_one).mp h
    · exfalso
      have heq : Subgroup.zpowers a ⊓ K = Subgroup.zpowers a :=
        Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [h5, h])
      exact haK (inf_eq_left.mp heq (Subgroup.mem_zpowers a) |> fun h => h)
  let f : Fin 5 × ↥K → ↥(Subgroup.centralizer {a}) := fun p =>
    ⟨a ^ (p.1 : ℕ) * p.2, Subgroup.mul_mem _ (hpc _) (hKc p.2.2)⟩
  have hinj : Function.Injective f := by
    rintro ⟨i, k⟩ ⟨j, k'⟩ h
    have h := congrArg Subtype.val h
    simp only [f] at h
    -- `a^(i-j) = k' k⁻¹`
    have hz : a ^ ((i : ℤ) - j) ∈ Subgroup.zpowers a ⊓ K := by
      refine ⟨Subgroup.zpow_mem_zpowers _ _, ?_⟩
      have : a ^ ((i : ℤ) - j) = (k' : G) * (k : G)⁻¹ := by
        have e1 : (a ^ (i : ℕ) : G) * k = a ^ (j : ℕ) * k' := h
        have e2 : a ^ ((i : ℤ) - j) = (a ^ (j : ℕ))⁻¹ * a ^ (i : ℕ) := by
          rw [sub_eq_neg_add, zpow_add, zpow_neg, zpow_natCast, zpow_natCast]
        generalize (a ^ (i : ℕ) : G) = x at e1 e2
        generalize (a ^ (j : ℕ) : G) = y at e1 e2
        generalize (k : G) = u at e1
        generalize (k' : G) = v at e1
        rw [e2]
        have : x = y * v * u⁻¹ := eq_mul_inv_of_mul_eq e1
        rw [this]; group
      rw [this]
      exact Subgroup.mul_mem _ k'.2 (Subgroup.inv_mem _ k.2)
    rw [hS, Subgroup.mem_bot] at hz
    have hdv : (5 : ℤ) ∣ (i : ℤ) - j := by
      have := orderOf_dvd_iff_zpow_eq_one.mpr hz
      rw [ha] at this
      exact_mod_cast this
    have hij : (i : ℤ) = j := by
      have := i.2; have := j.2
      omega
    have hij' : i = j := Fin.ext (by exact_mod_cast hij)
    subst hij'
    have : (k : G) = k' := mul_left_cancel h
    exact Prod.ext rfl (Subtype.ext this)
  have hcd : Nat.card (Fin 5 × ↥K) = 5 * Nat.card ↥K := by
    rw [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hbij : Function.Bijective f :=
    hinj.bijective_of_nat_card_le (by rw [hcd]; exact hcard)
  intro g hg
  obtain ⟨⟨i, k⟩, hk⟩ := hbij.2 ⟨g, hg⟩
  exact ⟨i, k, k.2, by simpa [f] using (congrArg Subtype.val hk).symm⟩

end CFSG.LeanEval.Ore.M3B
