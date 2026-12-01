module

public import LeanEval.Ore.Lie.ExcResidue.RootModel.Glue
public import LeanEval.Ore.Lie.ExcSmall.LeviInst

/-!
# The parabolic degree for `J = pathSet nodeE7` (certified executable model, WP3)
-/

public section

namespace CFSG.LeanEval.Ore.ExcResidue.RM

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore.ExcSmall

theorem parabolicDegree_E7 (α : Fin Tag.E7.rank → ℤ) :
    parabolicDegree Tag.E7 (pathSet nodeE7) α = α ⟨1, by decide⟩ := by
  classical
  unfold parabolicDegree
  rw [Finset.sum_eq_single (⟨1, by decide⟩ : Fin Tag.E7.rank)]
  · have : (⟨1, by decide⟩ : Fin Tag.E7.rank) ∉ pathSet nodeE7 := by
      simp only [pathSet, Set.mem_range, not_exists]
      intro a; revert a; decide
    simp [this]
  · intro i _ hi
    have : i ∈ pathSet nodeE7 := by
      simp only [pathSet, Set.mem_range]
      revert i hi; decide
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

end CFSG.LeanEval.Ore.ExcResidue.RM
