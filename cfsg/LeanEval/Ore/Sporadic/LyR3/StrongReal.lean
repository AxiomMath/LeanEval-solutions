module

public import LeanEval.Ore.Sporadic.Local.Absorb
public import LeanEval.Ore.Sporadic.Local.Sylow

/-!
# An element inverted by a group element: all its powers are commutators when its order is odd
-/

public section

namespace CFSG.LeanEval.Ore.LyR3

attribute [local instance] commutatorElement

/-- If `v g v⁻¹ = g⁻¹` and `orderOf g` is odd then every element of `⟨g⟩` is a commutator `[v, h]`. -/
theorem zpowers_subset_commutatorSet {G : Type*} [Group G] (v g : G) (hv : v * g * v⁻¹ = g⁻¹)
    (hodd : Odd (orderOf g)) : ∀ x ∈ Subgroup.zpowers g, x ∈ commutatorSet G := by
  intro x hx
  obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
  obtain ⟨k, hk⟩ := hodd
  -- orderOf g = 2k + 1, so g^(2*(k+1)) = g
  have hg : g ^ (2 * (k + 1)) = g := by
    have : 2 * (k + 1) = orderOf g + 1 := by omega
    rw [this, pow_succ, pow_orderOf_eq_one, one_mul]
  refine mem_commutatorSet_iff.2 ⟨v, g ^ (-(j * (k + 1 : ℤ))), ?_⟩
  set m : ℤ := -(j * (k + 1 : ℤ)) with hm
  have hvh : v * g ^ m * v⁻¹ = (g ^ m)⁻¹ := by
    rw [← conj_zpow, hv, inv_zpow]
  rw [commutatorElement_def, hvh, ← zpow_neg, ← zpow_add]
  have e : -m + -m = ((2 * (k + 1) : ℕ) : ℤ) * j := by rw [hm]; push_cast; ring
  rw [e, zpow_mul, zpow_natCast, hg]

end CFSG.LeanEval.Ore.LyR3
