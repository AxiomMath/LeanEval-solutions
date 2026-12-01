module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.Tactic.Group

/-!
# Lifting a commuting involution through a central extension of order 3

`H ≤ G`, `θ : H → J` onto with kernel `⟨ζ⟩`, `ζ` of order 3 central in `H`. If an involution of `J`
commutes with `θ d`, then an involution of `G` commutes with `d` (so for `d` with odd-order
`G`-centraliser, `θ d` has odd-order `J`-centraliser).
-/

public section

namespace CFSG.LeanEval.Ore

theorem lift_involution {G J : Type*} [Group G] [Group J] (H : Subgroup G) (θ : H →* J)
    (hθ : Function.Surjective θ) (ζ : G) (hζ3 : orderOf ζ = 3)
    (hker : ∀ d : H, θ d = 1 ↔ (d : G) ∈ Subgroup.zpowers ζ)
    (hcent : ∀ d : H, (d : G) * ζ = ζ * (d : G)) (d : H) (ū : J) (hū : orderOf ū = 2)
    (hc : ū * θ d = θ d * ū) : ∃ w : G, orderOf w = 2 ∧ w * (d : G) = (d : G) * w := by
  obtain ⟨u, rfl⟩ := hθ ū
  have hζ3' : ζ ^ 3 = 1 := by rw [← hζ3]; exact pow_orderOf_eq_one ζ
  have hū2 : θ u * θ u = 1 := by
    have := pow_orderOf_eq_one (θ u); rwa [hū, sq] at this
  -- u^2 ∈ ker, so (u^2)^3 = 1
  have hu2 : ((u ^ 2 : H) : G) ∈ Subgroup.zpowers ζ := by
    rw [← hker, map_pow, sq]; exact hū2
  have hcube : ((u ^ 2 : H) : G) ^ 3 = 1 := by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hu2
    rw [← hk, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hζ3', one_zpow]
  set w : H := u ^ 3 with hw
  have hw2 : w * w = 1 := by
    apply Subtype.ext
    simp only [Subgroup.coe_mul, Subgroup.coe_one, hw, Subgroup.coe_pow]
    have : ((u : G) ^ 3) * ((u : G) ^ 3) = ((u : G) ^ 2) ^ 3 := by
      rw [← pow_add, ← pow_mul]
    rw [this]
    simpa using hcube
  have hθw : θ w = θ u := by
    rw [hw, map_pow]
    have : θ u ^ 2 = 1 := by rw [sq]; exact hū2
    calc θ u ^ 3 = θ u ^ 2 * θ u := by rw [pow_succ]
      _ = θ u := by rw [this, one_mul]
  have hwne : w ≠ 1 := by
    intro h1
    rw [h1, map_one] at hθw
    rw [← hθw] at hū
    simp at hū
  have hw2' : orderOf (w : G) = 2 := by
    refine orderOf_eq_prime ?_ ?_
    · have := congrArg Subtype.val hw2
      simpa [sq] using this
    · intro h1; exact hwne (Subtype.ext h1)
  refine ⟨w, hw2', ?_⟩
  -- the commutator c = w d w⁻¹ d⁻¹ lies in ker
  set c : H := w * d * w⁻¹ * d⁻¹ with hcdef
  have hθc : θ c = 1 := by
    rw [hcdef]; simp only [map_mul, map_inv, hθw]
    calc θ u * θ d * (θ u)⁻¹ * (θ d)⁻¹ = (θ u * θ d) * (θ d * θ u)⁻¹ := by group
      _ = 1 := by rw [← hc]; simp
  have hcz : (c : G) ∈ Subgroup.zpowers ζ := (hker c).1 hθc
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 hcz
  have hcc : ∀ x : H, (x : G) * (c : G) = (c : G) * (x : G) := by
    intro x; rw [← hj]
    exact (Commute.zpow_right (show Commute (x : G) ζ from hcent x) j).eq
  have hc3 : (c : G) ^ 3 = 1 := by
    rw [← hj, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hζ3', one_zpow]
  -- d = w (c d) w⁻¹ = c * c * d
  have hwd : (w : G) * d * (w : G)⁻¹ = (c : G) * d := by
    have : (c : G) = (w : G) * d * (w : G)⁻¹ * (d : G)⁻¹ := by simp [hcdef]
    rw [this]; group
  have hww : (w : G) * (w : G) = 1 := by simpa using congrArg Subtype.val hw2
  have hwinv : (w : G)⁻¹ = w := inv_eq_of_mul_eq_one_right hww
  have hdd : (d : G) = (c : G) * (c : G) * d := by
    calc (d : G) = (w : G) * ((w : G) * d * (w : G)⁻¹) * (w : G)⁻¹ := by
          rw [hwinv]; calc (d : G) = (w * w) * d * (w * w) := by rw [hww]; group
            _ = _ := by group
      _ = (w : G) * ((c : G) * d) * (w : G)⁻¹ := by rw [hwd]
      _ = ((w : G) * (c : G) * (w : G)⁻¹) * ((w : G) * d * (w : G)⁻¹) := by group
      _ = (c : G) * ((c : G) * d) := by
          rw [hwd]
          have := hcc w
          have h' : (w : G) * (c : G) * (w : G)⁻¹ = (c : G) := by
            rw [this]; group
          rw [h']
      _ = (c : G) * (c : G) * d := by group
  have hc2 : (c : G) * (c : G) = 1 := by
    have : (c : G) * (c : G) * d = 1 * d := by rw [← hdd, one_mul]
    exact mul_right_cancel this
  have hc1 : (c : G) = 1 := by
    have : (c : G) = (c : G) ^ 3 * ((c : G) * (c : G))⁻¹ := by group
    rw [this, hc3, hc2]; simp
  rw [hc1] at hwd
  calc (w : G) * d = (w : G) * d * (w : G)⁻¹ * (w : G) := by group
    _ = d * w := by rw [hwd]; simp

end CFSG.LeanEval.Ore
