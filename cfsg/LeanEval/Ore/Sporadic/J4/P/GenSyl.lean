module

public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Tactic.Group

/-!
# Generic group theory for the `C(t)` of order `242` (J4-P, `p = 11`)
-/

public section

namespace CFSG.LeanEval.Ore.J4P

open Subgroup

variable {G : Type*} [Group G] [Finite G]

theorem sylow_conj_elt {p : ℕ} [Fact p.Prime] {H : Type*} [Group H] [Finite H] (P Q : Sylow p H)
    {q : H} (hq : q ∈ (Q : Subgroup H)) : ∃ g : H, g⁻¹ * q * g ∈ (P : Subgroup H) := by
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq H P Q
  refine ⟨g, ?_⟩
  rw [← hg, Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hq
  simpa [MulAut.smul_def, MulAut.conj_apply, mul_assoc] using hq

theorem involutions_conj_in_cent {t u0 u : G}
    (hC : Nat.card (centralizer ({t} : Set G)) = 242)
    (h0 : u0 * u0 = 1) (h0n : u0 ≠ 1) (hc0 : t * u0 = u0 * t)
    (h1 : u * u = 1) (h1n : u ≠ 1) (hc1 : t * u = u * t) :
    ∃ x : G, x * t = t * x ∧ x * u0 * x⁻¹ = u := by
  have hm0 : u0 ∈ centralizer ({t} : Set G) := mem_centralizer_singleton_iff.2 hc0.symm
  have hm1 : u ∈ centralizer ({t} : Set G) := mem_centralizer_singleton_iff.2 hc1.symm
  have ha2 : orderOf (⟨u0, hm0⟩ : centralizer ({t} : Set G)) = 2 :=
    orderOf_eq_prime (by ext; simpa [pow_two] using h0)
      (fun h => h0n (by simpa using congrArg Subtype.val h))
  have hb2 : orderOf (⟨u, hm1⟩ : centralizer ({t} : Set G)) = 2 :=
    orderOf_eq_prime (by ext; simpa [pow_two] using h1)
      (fun h => h1n (by simpa using congrArg Subtype.val h))
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfac : (Nat.card (centralizer ({t} : Set G))).factorization 2 = 1 := by
    rw [hC, Nat.factorization_def _ Nat.prime_two]
    have : padicValNat 2 242 = 1 := by decide +kernel
    exact this
  have hP : Nat.card (zpowers (⟨u0, hm0⟩ : centralizer ({t} : Set G))) =
      2 ^ (Nat.card (centralizer ({t} : Set G))).factorization 2 := by
    rw [hfac, Nat.card_zpowers, ha2]; norm_num
  have hQ : Nat.card (zpowers (⟨u, hm1⟩ : centralizer ({t} : Set G))) =
      2 ^ (Nat.card (centralizer ({t} : Set G))).factorization 2 := by
    rw [hfac, Nat.card_zpowers, hb2]; norm_num
  let P : Sylow 2 (centralizer ({t} : Set G)) := Sylow.ofCard _ hP
  let Q : Sylow 2 (centralizer ({t} : Set G)) := Sylow.ofCard _ hQ
  obtain ⟨g, hg⟩ := sylow_conj_elt P Q (q := ⟨u, hm1⟩) (mem_zpowers _)
  have hP' : (P : Subgroup (centralizer ({t} : Set G))) = zpowers ⟨u0, hm0⟩ := rfl
  rw [hP'] at hg
  obtain ⟨k, hk⟩ := mem_zpowers_iff.1 hg
  have hxk : g⁻¹ * ⟨u, hm1⟩ * g = ⟨u0, hm0⟩ := by
    set a : centralizer ({t} : Set G) := ⟨u0, hm0⟩
    set b : centralizer ({t} : Set G) := ⟨u, hm1⟩
    have hmod : a ^ k = a ^ (k % 2) := by
      have h := zpow_mod_orderOf a k
      rw [ha2] at h
      exact_mod_cast h.symm
    have hb1 : g⁻¹ * b * g ≠ 1 := by
      intro h
      have : b = 1 := by
        calc b = g * (g⁻¹ * b * g) * g⁻¹ := by group
          _ = 1 := by rw [h]; group
      exact h1n (congrArg Subtype.val this)
    rw [← hk, hmod] at hb1 ⊢
    rcases Int.emod_two_eq_zero_or_one k with h | h
    · rw [h] at hb1; simp at hb1
    · rw [h]; simp
  refine ⟨(g : G), ?_, ?_⟩
  · exact mem_centralizer_singleton_iff.1 g.2
  · have := congrArg Subtype.val (show ⟨u, hm1⟩ = g * ⟨u0, hm0⟩ * g⁻¹ by
      rw [← hxk]; group)
    simpa using this.symm

end CFSG.LeanEval.Ore.J4P
