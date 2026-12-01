module

public import LeanEval.Ore.Sporadic.MLoc.Defs
public import LeanEval.Ore.Sporadic.MLoc.CyclicSylow
public import CFSG.YGroups.Y443.Tri.Finiteness

/-!
# M-pure: every element of order `p` of `Gmat` is a commutator, for `p ∥ |M|`

No words and no exclusions: Burnside's normal `p`-complement theorem produces a normaliser
element acting non-trivially on any cyclic Sylow `p`-subgroup, then L1 with `K = 1`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.Open

theorem pure_of_exact {p : ℕ} (hp : p.Prime) (hnd : ¬ p ^ 2 ∣ monsterOrder)
    (hne : monsterOrder ≠ p) :
    ∀ g : Gmat, orderOf g = p → g ∈ commutatorSet Gmat := by
  obtain ⟨-, hs, hf⟩ := generated_rational_group_finite_simple
  haveI := hs; haveI := hf
  have hc := CFSG.YGroups.Y443.natCard_Gmat_eq_monsterOrder
  intro g hg
  exact Ore.CycSyl.mem_commutatorSet_of_orderOf hp (hc ▸ hnd) (hc ▸ hne) hg

theorem pure_29 : ∀ g : Gmat, orderOf g = 29 → g ∈ commutatorSet Gmat :=
  pure_of_exact (by norm_num) (by norm_num [monsterOrder]) (by norm_num [monsterOrder])
theorem pure_41 : ∀ g : Gmat, orderOf g = 41 → g ∈ commutatorSet Gmat :=
  pure_of_exact (by norm_num) (by norm_num [monsterOrder]) (by norm_num [monsterOrder])
theorem pure_59 : ∀ g : Gmat, orderOf g = 59 → g ∈ commutatorSet Gmat :=
  pure_of_exact (by norm_num) (by norm_num [monsterOrder]) (by norm_num [monsterOrder])
theorem pure_71 : ∀ g : Gmat, orderOf g = 71 → g ∈ commutatorSet Gmat :=
  pure_of_exact (by norm_num) (by norm_num [monsterOrder]) (by norm_num [monsterOrder])
theorem pure_47 : ∀ g : Gmat, orderOf g = 47 → g ∈ commutatorSet Gmat :=
  pure_of_exact (by norm_num) (by norm_num [monsterOrder]) (by norm_num [monsterOrder])
theorem pure_31 : ∀ g : Gmat, orderOf g = 31 → g ∈ commutatorSet Gmat :=
  pure_of_exact (by norm_num) (by norm_num [monsterOrder]) (by norm_num [monsterOrder])
theorem pure_23 : ∀ g : Gmat, orderOf g = 23 → g ∈ commutatorSet Gmat :=
  pure_of_exact (by norm_num) (by norm_num [monsterOrder]) (by norm_num [monsterOrder])
theorem pure_19 : ∀ g : Gmat, orderOf g = 19 → g ∈ commutatorSet Gmat :=
  pure_of_exact (by norm_num) (by norm_num [monsterOrder]) (by norm_num [monsterOrder])
theorem pure_17 : ∀ g : Gmat, orderOf g = 17 → g ∈ commutatorSet Gmat :=
  pure_of_exact (by norm_num) (by norm_num [monsterOrder]) (by norm_num [monsterOrder])

end CFSG.LeanEval.Ore.M
