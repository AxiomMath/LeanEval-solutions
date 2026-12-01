module

public import LeanEval.Ore.Sporadic.MLoc.Defs
public import CFSG.Monster.Existence.TwoB
public import CFSG.Monster.Existence.Census.TwoClasses
public import CFSG.Monster.Tri.GmatF1Type
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterFiveGmat

/-!
# Assembly, part 1: reduction of an element of order `2m` with no `Hmat`-conjugate to `g ^ m = tGmat`
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.NonReal

open CFSG.Monster.Generated CFSG.Monster.Existence CFSG.Monster.Tri

theorem cent_xGmat_le_HmatG' : Subgroup.centralizer ({xGmat} : Set Gmat) ≤ HmatG := by
  intro g hg
  have : g.1 ∈ (cent xGmat).map Gmat.subtype := ⟨g, hg, rfl⟩
  rw [map_cent_xGmat] at this
  exact Subgroup.mem_subgroupOf.2 this

theorem exists_conj_pow_eq_tGmat {m : ℕ} (hm : 0 < m) {g : Gmat} (hg : orderOf g = 2 * m)
    (hH : ∀ c : Gmat, c * g * c⁻¹ ∉ HmatG) : ∃ c : Gmat, (c * g * c⁻¹) ^ m = tGmat := by
  have hu : orderOf (g ^ m) = 2 := by
    rw [orderOf_pow' _ hm.ne', hg, Nat.gcd_eq_right (Dvd.intro_left 2 rfl), Nat.mul_div_cancel _ hm]
  have hgu : g * g ^ m = g ^ m * g := ((Commute.refl g).pow_right m).eq
  rcases Census.generated_group_two_involution_classes (g ^ m) hu with h | h
  · exfalso
    obtain ⟨c, hc⟩ := isConj_iff.1 h
    refine hH c⁻¹ ?_
    apply cent_xGmat_le_HmatG'
    rw [Subgroup.mem_centralizer_singleton_iff]
    have : c⁻¹ * g * c * xGmat = xGmat * (c⁻¹ * g * c) := by
      have e : xGmat = c⁻¹ * g ^ m * c := by rw [← hc]; group
      rw [e]
      calc c⁻¹ * g * c * (c⁻¹ * g ^ m * c) = c⁻¹ * (g * g ^ m) * c := by group
        _ = c⁻¹ * (g ^ m * g) * c := by rw [hgu]
        _ = c⁻¹ * g ^ m * c * (c⁻¹ * g * c) := by group
    simpa using this
  · obtain ⟨c, hc⟩ := isConj_iff.1 h
    refine ⟨c⁻¹, ?_⟩
    rw [conj_pow, ← hc]; group

end CFSG.LeanEval.Ore.M.NonReal
