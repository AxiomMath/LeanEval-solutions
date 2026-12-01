module

public import LeanEval.Ore.Lie.ExcSmall.LeviInst

/-!
# E6(4): the A5 path (remove `α2`)

Nodes `α1, α3, α4, α5, α6` (indices `0, 2, 3, 4, 5`); `m = 5`, `n = m + 1 = 6`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LeanEval.Ore.ExcSmall

@[expose] def nodeE6A5 : Fin 5 → Fin Tag.E6.rank := fun a =>
  ⟨(![0, 2, 3, 4, 5] : Fin 5 → ℕ) a, by revert a; decide⟩

theorem isPath_E6A5 : IsPath Tag.E6 5 nodeE6A5 := ⟨by decide, by decide, by decide⟩

theorem pathRootsOK_E6A5 : PathRootsOK Tag.E6 nodeE6A5 := by
  apply pathRootsOK_of_check
  decide +kernel

theorem exists_pathHom_E6A5 {K : Type} [Field K] [Finite K] :
    ∃ (ε : Fin 6 → Fin 6 → ℤ) (π : Matrix.SpecialLinearGroup (Fin 6) K →* ModGL Tag.E6 K),
      PathHomSpec nodeE6A5 ε π :=
  path_hom_ct (K := K) isPath_E6A5 pathRootsOK_E6A5 (Or.inr rfl)

end CFSG.LeanEval.Ore.ExcResidue
