module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.Outer.Interface
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.Outer.OutClassical
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.Outer.OutExceptional

/-!
# `LieOuterPolylog` from the classical and exceptional bounds

Blueprint node: `LieOuterPolylog` (`Outer/OuterPolylog`) in `BLUEPRINT.md`.
Main result: `|Out(S/Z)| ≤ C (r+1) (log₂ q + 1)`, combining `OutClassical` and
`OutExceptional`.
Reference: Nikolov–Segal, Ann. of Math. 165 (2007) (arXiv:1102.3037).
-/

@[expose] public section

namespace NikolovSegal.KeyThm.T1

/-- **Outer automorphism groups of groups of Lie type are polylogarithmic.** -/
theorem lieOuterPolylog : LieOuterPolylog := by
  obtain ⟨C₁, h₁⟩ := index_conj_range_le_classical
  obtain ⟨C₂, h₂⟩ := index_conj_range_le_exceptional
  refine ⟨C₁ + C₂, fun d => ?_⟩
  by_cases h : NikolovSegal.Quasisimple.LieOut.IsClassicalIdx d.1
  · calc _ ≤ C₁ * (NikolovSegal.T1.untwistedRank d.1 + 1) * (Nat.log 2 d.fieldOrder + 1) := h₁ d h
      _ ≤ _ := by gcongr; omega
  · calc _ ≤ C₂ * (Nat.log 2 d.fieldOrder + 1) := h₂ d h
      _ ≤ _ := by
        have : 1 ≤ NikolovSegal.T1.untwistedRank d.1 + 1 := by omega
        calc C₂ * (Nat.log 2 d.fieldOrder + 1)
            ≤ (C₁ + C₂) * 1 * (Nat.log 2 d.fieldOrder + 1) := by gcongr <;> omega
          _ ≤ _ := by gcongr

end NikolovSegal.KeyThm.T1
