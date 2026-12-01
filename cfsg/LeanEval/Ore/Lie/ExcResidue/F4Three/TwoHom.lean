module

public import LeanEval.Ore.Lie.ExcResidue.Q2Bit.Data
public import LeanEval.Ore.Lie.ExcResidue.Q2Bit.TwoHom
public import LeanEval.Ore.Lie.ExcSmall.LeviCT5

/-!
# F4(q): the two A2×A1 Levis as product homs `SL₃(K) × SL₂(K) →* ModGL F4 K`

* Levi a: A2 = {α1,α2} (long), A1 = {α4} (short).  Nodes `nodeF4A2`, `nodeF4A1` (Q2Bit.Data).
* Levi b: A2 = {α4,α3} (short), A1 = {α1} (long).  Nodes `nodeF4B2`, `nodeF4B1`.

Field-independent (`m ≤ 2`, so `path_hom_ct` needs no commutator-constant hypothesis).
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue.F4Three

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore.ExcSmall
  CFSG.LeanEval.Ore.ExcResidue.Q2Bit

/-- F4: the short `A₂` component `α4–α3`. -/
@[expose] def nodeF4B2 : Fin 2 → Fin Tag.F4.rank := fun a =>
  ⟨(![3, 2] : Fin 2 → ℕ) a, by revert a; decide⟩
/-- F4: the long `A₁` component `{α1}`. -/
@[expose] def nodeF4B1 : Fin 1 → Fin Tag.F4.rank := fun _ => ⟨0, by decide⟩

theorem isPath_F4B2 : IsPath Tag.F4 2 nodeF4B2 := ⟨by decide, by decide, by decide⟩
theorem isPath_F4B1 : IsPath Tag.F4 1 nodeF4B1 := ⟨by decide, by decide, by decide⟩

theorem orth_F4B : (∀ a b, Tag.F4.cartan (nodeF4B2 a) (nodeF4B1 b) = 0) ∧
    (∀ a b, Tag.F4.cartan (nodeF4B1 b) (nodeF4B2 a) = 0) := ⟨by decide, by decide⟩

theorem pathRootsOK_F4A1 : PathRootsOK Tag.F4 nodeF4A1 := by
  apply pathRootsOK_of_check
  decide +kernel

theorem pathRootsOK_F4A2 : PathRootsOK Tag.F4 nodeF4A2 := by
  apply pathRootsOK_of_check
  decide +kernel

theorem pathRootsOK_F4B1 : PathRootsOK Tag.F4 nodeF4B1 := by
  apply pathRootsOK_of_check
  decide +kernel

theorem pathRootsOK_F4B2 : PathRootsOK Tag.F4 nodeF4B2 := by
  apply pathRootsOK_of_check
  decide +kernel

theorem pathRoots2OK_F4B : PathRoots2OK Tag.F4 nodeF4B2 nodeF4B1 := by
  apply pathRoots2OK_of_check
  decide +kernel

variable {K : Type} [Field K] [Finite K]

theorem exists_twoHom_F4a : ∃ π : Matrix.SpecialLinearGroup (Fin 3) K ×
    Matrix.SpecialLinearGroup (Fin 2) K →* ModGL Tag.F4 K, TwoHomSpec nodeF4A2 nodeF4A1 π := by
  obtain ⟨ε₁, π₁, h₁⟩ := path_hom_ct (K := K) isPath_F4A2 pathRootsOK_F4A2 (Or.inl (by decide))
  obtain ⟨ε₂, π₂, h₂⟩ := path_hom_ct (K := K) isPath_F4A1 pathRootsOK_F4A1 (Or.inl (by decide))
  exact exists_twoHom (by decide) (by decide) isPath_F4A2 isPath_F4A1 orth_F4A.1 orth_F4A.2
    pathRoots2OK_F4A h₁ h₂

theorem exists_twoHom_F4b : ∃ π : Matrix.SpecialLinearGroup (Fin 3) K ×
    Matrix.SpecialLinearGroup (Fin 2) K →* ModGL Tag.F4 K, TwoHomSpec nodeF4B2 nodeF4B1 π := by
  obtain ⟨ε₁, π₁, h₁⟩ := path_hom_ct (K := K) isPath_F4B2 pathRootsOK_F4B2 (Or.inl (by decide))
  obtain ⟨ε₂, π₂, h₂⟩ := path_hom_ct (K := K) isPath_F4B1 pathRootsOK_F4B1 (Or.inl (by decide))
  exact exists_twoHom (by decide) (by decide) isPath_F4B2 isPath_F4B1 orth_F4B.1 orth_F4B.2
    pathRoots2OK_F4B h₁ h₂

end CFSG.LeanEval.Ore.ExcResidue.F4Three
