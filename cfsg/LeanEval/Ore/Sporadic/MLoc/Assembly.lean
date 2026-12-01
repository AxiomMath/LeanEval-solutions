module

public import LeanEval.Ore.Sporadic.MLoc.Inputs
public import LeanEval.Ore.Sporadic.MLoc.CoverInv2
public import LeanEval.Ore.Sporadic.MLoc.Inputs3A
public import CFSG.Monster.Existence.Census.TwoClasses
public import CFSG.Monster.Existence.TwoB
public import CFSG.YGroups.Y443.Tri.Finiteness
public import CFSG.RankThree.PartOne.SPOR.OuterM

/-!
# `ore_sporadic_M` from the named inputs (`MLoc.Inputs`)
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.Open CFSG.Monster.Existence

theorem natCard_Gmat : Nat.card Gmat = monsterOrder :=
  CFSG.YGroups.Y443.natCard_Gmat_eq_monsterOrder

theorem finite_Gmat : Finite Gmat :=
  Nat.finite_of_card_ne_zero (by rw [natCard_Gmat]; norm_num [monsterOrder])

theorem cent_xGmat_le_HmatG : Subgroup.centralizer ({xGmat} : Set Gmat) ≤ HmatG := by
  intro g hg
  have : g.1 ∈ (cent xGmat).map Gmat.subtype := ⟨g, hg, rfl⟩
  rw [map_cent_xGmat] at this
  exact Subgroup.mem_subgroupOf.2 this

theorem hrest (g : Gmat) (h1 : NoInvolComm g) (h2 : ¬ HasRootIn
    ({t3A, t3C, t5A, t7A, t11} : Set Gmat) g) : g ∈ commutatorSet Gmat := by
  have hg : NoInvol g := h1
  have hroot : ¬ GoodRoot g := by
    rintro ⟨t, ht, h1t, h⟩
    refine h2 ⟨t, ht, h1t, ?_⟩
    rcases h with h | h | h | h | h
    · exact ⟨_, by simp, h⟩
    · exact ⟨_, by simp, h⟩
    · exact ⟨_, by simp, h⟩
    · exact ⟨_, by simp, h⟩
    · exact ⟨_, by simp, h⟩
  rcases H_Excl g hg with h | h | h | h | h | h
  · exact absurd h hroot
  · exact H_27b g h hg
  · exact M_pure_29 g h
  · exact M_pure_41 g h
  · exact M_pure_59 g h
  · exact M_pure_71 g h

/-- Ore's conjecture for `Gmat`, from the named inputs. -/
theorem commutatorSet_Gmat_eq_univ : commutatorSet Gmat = Set.univ := by
  haveI := finite_Gmat
  refine commutatorSet_eq_univ_of_invol' xGmat tGmat
    CFSG.Monster.Existence.Census.generated_group_two_involution_classes
    (fun g hg => M_hmat g (cent_xGmat_le_HmatG hg)) H_Cgen
    {t3A, t3C, t5A, t7A, t11} ?_ hrest
  intro r hr
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  exacts [fun g hg hz hn => M_local_3A' g hg hz hn, fun g hg _ _ => M_local_3C g hg,
    fun g hg _ _ => M_local_5A g hg, fun g hg _ _ => M_local_7A g hg,
    fun g hg _ _ => M_local_11 g hg]

end CFSG.LeanEval.Ore.M
