module

public import LeanEval.Ore.Lie.ReeF4.Assembly
public import CFSG.LieType.Simplicity.ReeLarge
public import CFSG.LieType.Ree.LargeReeFixedGroupOddCore

/-!
# The Borel part of Ore for `²F₄` comes for free from the non-Borel part

`core_Γ(B) = 1` (the corpus facts `le_center_of_le_reeBorelPart`, `large_Ree_fixed_group_center_trivial`),
so every `g ∈ B`, `g ≠ 1`, has a conjugate outside `B`; commutator sets are conjugation invariant.
This replaces `borel_mem_of_nonregular` / `ree4_borel_of_regular`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Ree CFSG.LieType.Simplicity
  CFSG.LieType.Ree.ReeTag

variable {m : ℕ} {K : Type} [Field K] [Finite K] [CharP K ReeTag.F4.prime]

theorem ree4_center_trivial (hm : 0 < m) (hK : Nat.card K = 2 ^ (2 * m + 1)) :
    Subgroup.center (reeFixed ReeTag.F4 K m) = ⊥ := by
  rw [eq_bot_iff]
  intro z hz
  rw [Subgroup.mem_bot]
  have h1 : reeFixedEquivReeGamma K m z ∈ Subgroup.center (F4.reeGamma K m) := by
    refine Subgroup.mem_center_iff.2 fun w' => ?_
    obtain ⟨w, rfl⟩ := (reeFixedEquivReeGamma K m).surjective w'
    rw [← map_mul, ← map_mul, (Subgroup.mem_center_iff.1 hz) w]
  rw [large_Ree_fixed_group_center_trivial m K hK, Subgroup.mem_bot] at h1
  exact (reeFixedEquivReeGamma K m).injective (h1.trans (map_one _).symm)

theorem ree4_normalClosure_unip (hm : 0 < m) (hK : Nat.card K = 2 ^ (2 * m + 1)) :
    Subgroup.normalClosure (reeUnipPart ReeTag.F4 K m : Set (reeFixed ReeTag.F4 K m)) = ⊤ := by
  have hperf : Group.IsPerfect (reeFixed ReeTag.F4 K m) := ⟨commutator_reeFixed_F4 m hm hK⟩
  have hB := isSolvable_reeBorelPart (t := ReeTag.F4) (K := K) m
  exact CFSG.LieType.TitsSimplicity.eq_top_of_sup_eq_top hperf hB
    (sup_reeBorelPart_eq_top_F4 _ (not_normalClosure_le_reeBorelPart m))

theorem ree4_exists_conj_not_mem_B (hm : 0 < m) (hK : Nat.card K = 2 ^ (2 * m + 1))
    {g : reeFixed ReeTag.F4 K m} (hg : g ≠ 1) :
    ∃ y : reeFixed ReeTag.F4 K m, y * g * y⁻¹ ∉ reeBorelPart ReeTag.F4 K m := by
  by_contra hcon
  push Not at hcon
  have hle : Subgroup.normalClosure ({g} : Set (reeFixed ReeTag.F4 K m)) ≤
      reeBorelPart ReeTag.F4 K m := by
    show Subgroup.closure (Group.conjugatesOfSet ({g} : Set (reeFixed ReeTag.F4 K m))) ≤ _
    refine (Subgroup.closure_le _).2 fun y hy => ?_
    obtain ⟨b, hb, hyb⟩ := Group.mem_conjugatesOfSet_iff.1 hy
    rw [Set.mem_singleton_iff] at hb
    subst hb
    obtain ⟨c, hc⟩ := isConj_iff.1 hyb
    rw [← hc]
    exact hcon c
  have hc := le_center_of_le_reeBorelPart (ree4_normalClosure_unip hm hK)
    (Subgroup.normalClosure {g}) hle
  rw [ree4_center_trivial hm hK, le_bot_iff] at hc
  exact hg (by
    have : g ∈ Subgroup.normalClosure ({g} : Set (reeFixed ReeTag.F4 K m)) :=
      Subgroup.subset_normalClosure rfl
    rw [hc] at this
    exact this)

/-- **The Borel part of Ore for `²F₄`** follows from the non-Borel part (`m ≥ 1`). -/
theorem ree4_borel_of_nonBorel (hm : 0 < m) (hK : Nat.card K = 2 ^ (2 * m + 1))
    (hnon : ∀ g : reeFixed ReeTag.F4 K m, g ∉ reeBorelPart ReeTag.F4 K m →
      g ∈ commutatorSet (reeFixed ReeTag.F4 K m))
    (g : reeFixed ReeTag.F4 K m) : g ∈ commutatorSet (reeFixed ReeTag.F4 K m) := by
  by_cases hg : g = 1
  · subst hg
    exact ⟨1, 1, by simp⟩
  obtain ⟨y, hy⟩ := ree4_exists_conj_not_mem_B hm hK hg
  have := conj_mem_commutatorSet_of_mem y⁻¹ (hnon _ hy)
  have e : y⁻¹ * (y * g * y⁻¹) * y⁻¹⁻¹ = g := by group
  rwa [e] at this

end CFSG.LeanEval.Ore
