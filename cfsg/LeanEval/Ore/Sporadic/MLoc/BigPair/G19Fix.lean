module

public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.GroupAction.ConjAct

/-!
# Fixed Sylow subgroups under an element of prime-power order

`exists_fixed_sylow`: if `g` has order `r ^ k` (`r` prime) and `r ∤ |Syl_p(N)|` for a normal
subgroup `N`, then conjugation by `g` normalises some Sylow `p`-subgroup of `N`.
-/

public section

namespace CFSG.LeanEval.Ore.M.BigPair

open Subgroup

variable {G : Type*} [Group G] [Finite G]

theorem exists_fixed_sylow (N : Subgroup G) [N.Normal] {p r k : ℕ} [Fact p.Prime] [hr : Fact r.Prime]
    {g : G} (hg : orderOf g = r ^ k) (hcard : ¬ r ∣ Nat.card (Sylow p N)) :
    ∃ P : Sylow p N, ∀ i : ℤ, ∀ n : N, n ∈ (P : Subgroup N) →
      g ^ i * (n : G) * (g ^ i)⁻¹ ∈ (P : Subgroup N).map N.subtype := by
  set c : ConjAct G := ConjAct.toConjAct g
  set A : Subgroup (ConjAct G) := zpowers c
  have hA : IsPGroup r A := by
    apply IsPGroup.of_card (n := k)
    rw [Nat.card_zpowers]
    simpa [c] using hg
  have hmod := hA.card_modEq_card_fixedPoints (Sylow p N)
  have hne : (MulAction.fixedPoints A (Sylow p N)).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h0 : Nat.card (MulAction.fixedPoints A (Sylow p N)) = 0 := by
      rw [hemp]; simp
    rw [h0] at hmod
    exact hcard (Nat.modEq_zero_iff_dvd.mp hmod)
  obtain ⟨P, hP⟩ := hne
  refine ⟨P, fun i n hn => ?_⟩
  have hfix : (⟨c ^ i, zpow_mem_zpowers c i⟩ : A) • P = P := hP _
  have hmem : (⟨c ^ i, zpow_mem_zpowers c i⟩ : A) • n ∈ (P : Subgroup N) := by
    rw [← hfix]
    exact Subgroup.smul_mem_pointwise_smul _ _ _ hn
  refine ⟨_, hmem, ?_⟩
  change ((c ^ i • n : N) : G) = _
  rw [ConjAct.Subgroup.val_conj_smul, ConjAct.smul_def]
  simp [c]

/-- an element of prime order `r` normalising a subgroup `S` with `|S| < r` centralises `S` -/
theorem commute_of_normalizes_small {r : ℕ} (hr : r.Prime) {g : G} (hg : orderOf g = r)
    (S : Subgroup G) (hS : ∀ i : ℤ, ∀ t ∈ S, g ^ i * t * (g ^ i)⁻¹ ∈ S) (hlt : Nat.card S < r)
    {t : G} (ht : t ∈ S) : g * t = t * g := by
  set c : ConjAct G := ConjAct.toConjAct g
  set A : Subgroup (ConjAct G) := zpowers c
  have horb_sub : MulAction.orbit A t ⊆ (S : Set G) := by
    rintro _ ⟨⟨a, ha⟩, rfl⟩
    obtain ⟨i, rfl⟩ := mem_zpowers_iff.mp ha
    change (c ^ i) • t ∈ S
    rw [ConjAct.smul_def]
    simpa [c] using hS i t ht
  have hle : Nat.card (MulAction.orbit A t) ≤ Nat.card S :=
    Nat.card_mono (Set.toFinite _) horb_sub
  have hdvd : Nat.card (MulAction.orbit A t) ∣ r := by
    rw [Nat.card_coe_set_eq, ← MulAction.index_stabilizer, ← hg]
    have : Nat.card A = orderOf g := by
      rw [Nat.card_zpowers]; simp [c]
    rw [← this]
    exact Subgroup.index_dvd_card _
  have h1 : Nat.card (MulAction.orbit A t) = 1 := by
    rcases (Nat.dvd_prime hr).mp hdvd with h | h
    · exact h
    · omega
  have hsub : Subsingleton (MulAction.orbit A t) := (Nat.card_eq_one_iff_unique.mp h1).1
  have hc : (⟨c, mem_zpowers c⟩ : A) • t = t := by
    have := hsub.elim ⟨_, MulAction.mem_orbit t ⟨c, mem_zpowers c⟩⟩ ⟨t, MulAction.mem_orbit_self t⟩
    exact congrArg Subtype.val this
  change c • t = t at hc
  rw [ConjAct.smul_def] at hc
  simp only [c, ConjAct.ofConjAct_toConjAct] at hc
  calc g * t = g * t * g⁻¹ * g := by group
    _ = t * g := by rw [hc]

end CFSG.LeanEval.Ore.M.BigPair
