module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.Assembly.LieType
public import LeanEval.Ore.Lie.EllersGordeev
public import LeanEval.Ore.Lie.TwistedE6.G.Bridge
public import LeanEval.Ore.Lie.TwistedE6.G.TwoCore

/-!
# ²E6(2) : sorried statement (piece of `twistedE6_tiny`, `q = 2`)
-/

public section

namespace CFSG.LeanEval.Ore

open TauCeti CFSG.LieType.Steinberg.TwistedE6 CFSG.LeanEval.Ore.E6T

theorem twistedE6_two (q : TauCeti.PrimePower) (hv : (.twistedE6 q : LieTypeIndex).Valid)
    (hq : q.p ^ q.exponent = 2)
    [Finite (ValidLieTypeIndex.Group ⟨.twistedE6 q, hv⟩)] [IsSimpleGroup (ValidLieTypeIndex.Group ⟨.twistedE6 q, hv⟩)]
    (hnc : ¬ IsMulCommutative (ValidLieTypeIndex.Group ⟨.twistedE6 q, hv⟩)) :
    commutatorSet (ValidLieTypeIndex.Group ⟨.twistedE6 q, hv⟩) = Set.univ := by
  obtain ⟨k, _, _, θ, hθ, hk, hFr, π, hπ⟩ := e6t_bridge q hv
  have hqc : q.card = 2 := by rw [PrimePower.card_def]; exact hq
  rw [hqc] at hk hFr
  set C := ValidLieTypeIndex.Group ⟨.twistedE6 q, hv⟩
  have hZ : Subgroup.center C = ⊥ := by
    rcases (Subgroup.center C).normal_of_characteristic.eq_bot_or_eq_top with h | h
    · exact h
    · exact absurd ⟨⟨fun a b => by
        have := (Subgroup.mem_center_iff.1 (h ▸ Subgroup.mem_top b : b ∈ Subgroup.center C)) a
        exact this⟩⟩ hnc
  have hcen : ∀ w ∈ Subgroup.center (fixedGroup k θ), π w = 1 := by
    intro w hw
    have hc : π w ∈ Subgroup.center C := by
      rw [Subgroup.mem_center_iff]
      intro c
      obtain ⟨x, rfl⟩ := hπ c
      rw [← map_mul, ← map_mul, (Subgroup.mem_center_iff.1 hw) x]
    rw [hZ] at hc
    exact hc
  refine Set.eq_univ_of_forall fun c => ?_
  obtain ⟨g, rfl⟩ := hπ c
  by_cases hg : g ∈ Subgroup.center (fixedGroup k θ)
  · rw [hcen g hg]
    exact ⟨1, 1, by simp⟩
  · obtain ⟨z, hz, a, b, hab⟩ := TwistedE6Core.two_core hθ hk hFr g hg
    refine ⟨π a, π b, ?_⟩
    have h1 : π g = π (z⁻¹ * g) := by
      have : g = z * (z⁻¹ * g) := by group
      conv_lhs => rw [this]
      rw [map_mul, hcen z hz, one_mul]
    rw [h1, ← hab]
    simp

end CFSG.LeanEval.Ore
