module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.Assembly.LieType
public import LeanEval.Ore.Lie.EllersGordeev
public import LeanEval.Ore.Lie.TwistedE6.G.Bridge
public import LeanEval.Ore.Lie.TwistedE6.G.Inputs
public import LeanEval.Ore.Lie.TwistedE6.G.RoutePEG

/-!
# ²E6(5): sorried statement (twisted route P)

No regular torus element exists at `q = 5` (brute force, `numerics/2e6_reg.py`), so the
Ellers–Gordeev data of `twistedE6_gaussData` (needs `6 < q`) is unavailable. Route: twisted route P with
the Levi `A1(q) × A2(q²)` (remove relative node 1, `m = 3`), `λ ∈ F_5^×` of order 4, and the Gauss
decomposition with `t = 1` (valid for `q ≥ 5`). See tasks/2e6.md.
-/

public section

namespace CFSG.LeanEval.Ore

open TauCeti CFSG.LeanEval.Ore.E6T CFSG.LieType.Steinberg.TwistedE6

theorem twistedE6_five (q : TauCeti.PrimePower) (hv : (.twistedE6 q : LieTypeIndex).Valid)
    (hq : q.p ^ q.exponent = 5)
    [Finite (ValidLieTypeIndex.Group ⟨.twistedE6 q, hv⟩)] [IsSimpleGroup (ValidLieTypeIndex.Group ⟨.twistedE6 q, hv⟩)]
    (hnc : ¬ IsMulCommutative (ValidLieTypeIndex.Group ⟨.twistedE6 q, hv⟩)) :
    commutatorSet (ValidLieTypeIndex.Group ⟨.twistedE6 q, hv⟩) = Set.univ := by
  obtain ⟨k, _, _, θ, hθ, hk, hFr, π, hπ⟩ := e6t_bridge q hv
  have hqc : q.card = 5 := by rw [PrimePower.card_def]; exact hq
  rw [hqc] at hk hFr
  set C := ValidLieTypeIndex.Group ⟨.twistedE6 q, hv⟩
  have hZ : Subgroup.center C = ⊥ := by
    rcases (Subgroup.center C).normal_of_characteristic.eq_bot_or_eq_top with h | h
    · exact h
    · exact absurd ⟨⟨fun a b => by
        have := (Subgroup.mem_center_iff.1 (h ▸ Subgroup.mem_top b : b ∈ Subgroup.center C)) a
        exact this⟩⟩ hnc
  refine Set.eq_univ_of_forall fun c => ?_
  obtain ⟨g, rfl⟩ := hπ c
  by_cases hg : g ∈ Subgroup.center (fixedGroup k θ)
  · have hc : π g ∈ Subgroup.center C := by
      rw [Subgroup.mem_center_iff]
      intro c
      obtain ⟨x, rfl⟩ := hπ c
      rw [← map_mul, ← map_mul, (Subgroup.mem_center_iff.1 hg) x]
    rw [hZ] at hc
    have h1 : π g = 1 := hc
    rw [h1]
    exact ⟨1, 1, by simp⟩
  · obtain ⟨kk, V, U, hV, hU, he⟩ := e6t_gauss θ 5 hθ hk hFr le_rfl g hg
    obtain ⟨a, b, hab⟩ := TwistedE6Core.routeP_e6t_proved hθ hk hFr g ⟨kk, V, hV, U, hU, he⟩
    exact ⟨π a, π b, by rw [← hab]; simp⟩

end CFSG.LeanEval.Ore
