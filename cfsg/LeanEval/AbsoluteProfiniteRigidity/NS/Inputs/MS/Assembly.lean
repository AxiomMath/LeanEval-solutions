module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.Alt
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.LieExc
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.Classical.Families
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.ClassBoundFamilies
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.Sporadic
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Catalog

/-!
# Mann–Shalev growth: assembly from the leaves
-/

@[expose] public section

namespace NikolovSegal.MS

open NikolovSegal.RelComm TauCeti

universe u

/-- The statement `MaxSubgroupGrowthASWeak` from the leaves. -/
theorem maxSubgroupGrowthASWeak_of_leaves (hCFSG : TauCeti.ClassificationStatement.{u}) :
    MaxSubgroupGrowthASWeak.{u} := by
  obtain ⟨Ca, hCa⟩ := classBoundT_alt
    (ONS.boundedGenSimple_down (boundedGenSimple_of_classification hCFSG))
  obtain ⟨C1, h1⟩ := Forms.classBoundT_lie_classical' hCFSG
  obtain ⟨C2, h2⟩ := classBoundT_lie_exceptional hCFSG
  obtain ⟨C3, h3⟩ := classBoundT_lie_suzukiRee hCFSG
  obtain ⟨Cs, hCs⟩ := socleCountBound_sporadic
  let C := max (max (Ca + 1) (3 * max C1 (max C2 C3) + 1)) Cs
  refine ⟨C, fun A _ _ S hS t => ?_⟩
  have hnab : Quasisimple.IsNonabSimple S := ⟨inferInstance, hS.2.1, hS.2.2.1⟩
  have key := Quasisimple.simple_cases hCFSG (fun S _ => SocleCountBound C S)
    (fun e h => h.of_mulEquiv e) ?_ ?_ ?_ S hnab
  · exact key A S hS ⟨MulEquiv.refl _⟩ t
  · intro n hn
    exact ((socleCountBound_of_classBoundT (hCa n hn)).mono
      ((Nat.le_max_left _ _).trans (Nat.le_max_left _ _)))
  · intro d
    set Cl := max C1 (max C2 C3) with hCl
    have hle : 3 * Cl + 1 ≤ C :=
      le_max_of_le_left (le_max_of_le_right (by omega))
    have fin : ∀ {C₀}, ClassBoundT C₀ (ULift.{u} d.Group) → C₀ ≤ Cl →
        SocleCountBound C (ULift.{u} d.Group) := fun h hc =>
      ((socleCountBound_of_classBoundT (h.mono hc)).mono (by omega))
    rcases lie_cases d with hc | he | hs
    · exact fin (h1 d hc) (Nat.le_max_left _ _)
    · exact fin (h2 d he) ((Nat.le_max_left _ _).trans (Nat.le_max_right _ _))
    · exact fin (h3 d hs) ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _))
  · intro s
    exact (hCs s).mono (Nat.le_max_right _ _)

end NikolovSegal.MS
