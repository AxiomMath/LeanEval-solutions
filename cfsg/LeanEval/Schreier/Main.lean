module

public import CFSG.RankThree.PartOne.TCB.SchreierFinal
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Classification

/-!
# Schreier's conjecture from the classification

`outer_solvable`: for every finite simple group `S`, `Out(S) = Aut(S)/Inn(S)` is solvable, assuming
the classification statement `hCFSG`. The nonabelian case is the corpus theorem
`CFSG.RankThree.PartOne.TCB.schreierFor_inCatalog_holds` (Schreier for every group in the CFSG
catalogue); the abelian case is elementary (an abelian simple group is cyclic, so its automorphisms
are power maps and commute).
-/

public section

namespace CFSG.Applications.LeanEval.Schreier

open CFSG.ComponentClassification.OuterAutomorphisms

/-- The automorphisms of a cyclic group commute: each one is a power map. -/
theorem mulAut_commute_of_isCyclic (S : Type) [Group S] [IsCyclic S] (f h : MulAut S) :
    f * h = h * f := by
  obtain ⟨m, hm⟩ := (f : S →* S).map_cyclic
  obtain ⟨k, hk⟩ := (h : S →* S).map_cyclic
  ext x
  change f (h x) = h (f x)
  have hf : ∀ y, f y = y ^ m := hm
  have hh : ∀ y, h y = y ^ k := hk
  rw [hf, hh, hh, hf, ← zpow_mul, ← zpow_mul, mul_comm]

theorem outer_solvable (hCFSG : TauCeti.ClassificationStatement.{0})
    (S : Type) [Group S] [Finite S] [IsSimpleGroup S] : Group.IsSolvable (Outer S) := by
  by_cases hnc : ∃ a b : S, a * b ≠ b * a
  · exact CFSG.RankThree.PartOne.TCB.schreierFor_inCatalog_holds S hnc
      (TauCeti.classificationStatement_iff.1 hCFSG S)
  · push_neg at hnc
    letI : CommGroup S := { (inferInstance : Group S) with mul_comm := hnc }
    haveI : IsCyclic S := IsSimpleGroup.isCyclic
    haveI : Group.IsSolvable (MulAut S) :=
      isSolvable_of_comm (mulAut_commute_of_isCyclic S)
    exact Group.isSolvable_of_surjective (QuotientGroup.mk'_surjective (inner S))

end CFSG.Applications.LeanEval.Schreier
