module

public import LeanEval.Ore.Lie.ExcSmall.LeviInst

/-!
# Levi data for E6(2) and F4(2) with an A1 factor (q2bit)

Levis chosen to match the bit lemma (`BitStep.lean`, 309b7409):
* E6: remove α5 (index 4): A1 = {α6} (index 5), A4 = α1–α3–α4–α2 (indices 0,2,3,1).
* F4: remove α3 (index 2): A1 = {α4} (index 3), A2 = α1–α2 (indices 0,1).
-/

public section

namespace CFSG.LeanEval.Ore.ExcResidue.Q2Bit

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LeanEval.Ore.ExcSmall

/-- E6: the `A₁` component `{α6}`. -/
@[expose] def nodeE6A1 : Fin 1 → Fin Tag.E6.rank := fun _ => ⟨5, by decide⟩
/-- E6: the `A₄` component `α1–α3–α4–α2`. -/
@[expose] def nodeE6A4 : Fin 4 → Fin Tag.E6.rank := fun a =>
  ⟨(![0, 2, 3, 1] : Fin 4 → ℕ) a, by revert a; decide⟩
/-- F4: the `A₁` component `{α4}`. -/
@[expose] def nodeF4A1 : Fin 1 → Fin Tag.F4.rank := fun _ => ⟨3, by decide⟩
/-- F4: the `A₂` component `α1–α2`. -/
@[expose] def nodeF4A2 : Fin 2 → Fin Tag.F4.rank := fun a =>
  ⟨(![0, 1] : Fin 2 → ℕ) a, by revert a; decide⟩

theorem isPath_E6A1 : IsPath Tag.E6 1 nodeE6A1 := ⟨by decide, by decide, by decide⟩
theorem isPath_E6A4 : IsPath Tag.E6 4 nodeE6A4 := ⟨by decide, by decide, by decide⟩
theorem isPath_F4A1 : IsPath Tag.F4 1 nodeF4A1 := ⟨by decide, by decide, by decide⟩
theorem isPath_F4A2 : IsPath Tag.F4 2 nodeF4A2 := ⟨by decide, by decide, by decide⟩

theorem orth_E6A : (∀ a b, Tag.E6.cartan (nodeE6A4 a) (nodeE6A1 b) = 0) ∧
    (∀ a b, Tag.E6.cartan (nodeE6A1 b) (nodeE6A4 a) = 0) := ⟨by decide, by decide⟩
theorem orth_F4A : (∀ a b, Tag.F4.cartan (nodeF4A2 a) (nodeF4A1 b) = 0) ∧
    (∀ a b, Tag.F4.cartan (nodeF4A1 b) (nodeF4A2 a) = 0) := ⟨by decide, by decide⟩

theorem pathRoots2OK_E6A : PathRoots2OK Tag.E6 nodeE6A4 nodeE6A1 := by
  apply pathRoots2OK_of_check
  decide +kernel

theorem pathRoots2OK_F4A : PathRoots2OK Tag.F4 nodeF4A2 nodeF4A1 := by
  apply pathRoots2OK_of_check
  decide +kernel

end CFSG.LeanEval.Ore.ExcResidue.Q2Bit
