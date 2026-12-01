module

public import LeanEval.Ore.Sporadic.Local.Absorb
public import LeanEval.Ore.Sporadic.Local.Sylow

/-!
# Cyclic-centraliser stages

If `|C_G(t)| = p = orderOf t` and some `n` satisfies `n t n⁻¹ = t^(m+1)` with `gcd(m, p) = 1`, then every element
of `C_G(t) = ⟨t⟩` is a commutator (L1 with `K = ⊥`).
-/

public section

namespace CFSG.LeanEval.Ore.LyR3

attribute [local instance] commutatorElement

theorem cyclic_stage {G : Type*} [Group G] [Finite G] (t n : G) (p m : ℕ) (hp : p.Prime)
    (ho : orderOf t = p) (hc : Nat.card (Subgroup.centralizer ({t} : Set G)) = p)
    (hconj : n * t * n⁻¹ = t ^ (m + 1)) (hcop : Nat.Coprime m p) :
    ∀ g ∈ Subgroup.centralizer ({t} : Set G), g ∈ commutatorSet G := by
  intro g hg
  have hle : Subgroup.zpowers t ≤ Subgroup.centralizer ({t} : Set G) := by
    rw [Subgroup.zpowers_le, Subgroup.mem_centralizer_iff]
    intro y hy
    rw [Set.mem_singleton_iff.1 hy]
  have hz : Nat.card (Subgroup.zpowers t) = p := by rw [Nat.card_zpowers, ho]
  have heq : Subgroup.zpowers t = Subgroup.centralizer ({t} : Set G) :=
    Subgroup.eq_of_le_of_card_ge hle (by rw [hz, hc])
  have hmem : g ∈ Subgroup.zpowers t := heq ▸ hg
  obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.1 hmem
  have hpos : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hjz : t ^ j = t ^ (j % (p : ℤ)).toNat := by
    have h0 : 0 ≤ j % (p : ℤ) := Int.emod_nonneg _ hpos.ne'
    rw [← zpow_natCast, Int.toNat_of_nonneg h0, ← ho, zpow_mod_orderOf]
  have key := pow_mul_mem_commutatorSet (⊥ : Subgroup G) t n p m hp ho hconj hcop
    (fun k hk => by rw [Subgroup.mem_bot.1 hk]; simp)
    (fun k hk => by rw [Subgroup.mem_bot.1 hk]; simp)
    (fun k hk => ⟨1, Subgroup.one_mem _, 1, Subgroup.one_mem _, by
      rw [Subgroup.mem_bot.1 hk]; simp [commutatorElement_def]⟩) (j % (p : ℤ)).toNat 1
    (Subgroup.one_mem _)
  rw [hjz]
  simpa using key

end CFSG.LeanEval.Ore.LyR3
