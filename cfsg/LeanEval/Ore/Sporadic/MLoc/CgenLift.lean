module

public import LeanEval.Ore.Sporadic.BMBridge
public import LeanEval.Ore.Sporadic.MLoc.Defs

/-!
# `L_Blift`: Ore(B) pulled back along `πB : C(tStar) → B`

If every element of `B` is a commutator, then every `g ∈ Cgen = C(tGmat)` satisfies
`g ∈ commutatorSet Gmat ∨ g * tGmat ∈ commutatorSet Gmat` (the kernel of `πB` is `⟨tGmat⟩`).
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.Monster.Existence CFSG.Monster.Tri CFSG.Blueprint
open scoped commutatorElement

theorem L_Blift (oreB : ∀ b : NativeSporadic.B, b ∈ commutatorSet NativeSporadic.B)
    (g : Gmat) (hg : g ∈ Subgroup.centralizer ({tGmat} : Set Gmat)) :
    g ∈ commutatorSet Gmat ∨ g * tGmat ∈ commutatorSet Gmat := by
  let x : ↥(cent tGmat) := ⟨g, hg⟩
  let tC : ↥(cent tGmat) := ⟨tGmat, Subgroup.mem_centralizer_singleton_iff.2 rfl⟩
  obtain ⟨g', hg'c, hπ⟩ := BM.πB_commutator_lift (oreB (BM.πB x))
  have hker : x⁻¹ * g' ∈ BM.πB.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hπ, inv_mul_cancel]
  rw [BM.πB_ker] at hker
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hker
  have htt : tC * tC = 1 := Subtype.ext (by
    have h2 : tGmat ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.1 (by rw [orderOf_tGmat])
    simpa [sq] using h2)
  have hk2 : tC ^ k = 1 ∨ tC ^ k = tC := by
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · left; rw [← two_mul, zpow_mul, zpow_two, htt, one_zpow]
    · right; rw [zpow_add, zpow_one, zpow_mul, zpow_two, htt, one_zpow, one_mul]
  have hg'x : g' = x * tC ^ k := by rw [hk]; group
  have hcs : ∀ y : ↥(cent tGmat), y ∈ commutatorSet ↥(cent tGmat) →
      (y : Gmat) ∈ commutatorSet Gmat := by
    rintro y ⟨a, b, rfl⟩
    exact ⟨a, b, by simp [commutatorElement_def]⟩
  have hc := hcs g' hg'c
  rcases hk2 with h | h
  · left; rw [hg'x, h, mul_one] at hc; exact hc
  · right; rw [hg'x, h] at hc; exact hc

end CFSG.LeanEval.Ore.M
