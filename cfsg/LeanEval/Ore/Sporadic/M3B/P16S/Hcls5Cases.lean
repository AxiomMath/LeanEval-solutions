module

public import LeanEval.Ore.Sporadic.M3B.P16S.Hcls5E1
public import LeanEval.Ore.Sporadic.M3B.P16S.Hcls5E2
public import LeanEval.Ore.Sporadic.M3B.P16S.Hcls5E3
public import LeanEval.Ore.Sporadic.M3B.P16S.Hcls5E4

public section

namespace CFSG.LeanEval.Ore.M3B.H5

theorem P_cases (i j : ℕ) (hi : i < 5) (hj : j < 5) (h0 : ¬ (i = 0 ∧ j = 0)) :
    (∃ h ∈ rhoH0.range, (S1 ^ i * S2 ^ j) * h = h * S1) ∨
      (∃ h ∈ rhoH0.range, (S1 ^ i * S2 ^ j) * h = h * S2) := by
  interval_cases i <;> interval_cases j
  · exact absurd ⟨rfl, rfl⟩ h0
  · exact Or.inr el01
  · exact Or.inr el02
  · exact Or.inr el03
  · exact Or.inr el04
  · exact Or.inl el10
  · exact Or.inl el11
  · exact Or.inl el12
  · exact Or.inr el13
  · exact Or.inr el14
  · exact Or.inl el20
  · exact Or.inr el21
  · exact Or.inl el22
  · exact Or.inr el23
  · exact Or.inl el24
  · exact Or.inl el30
  · exact Or.inl el31
  · exact Or.inr el32
  · exact Or.inl el33
  · exact Or.inr el34
  · exact Or.inl el40
  · exact Or.inr el41
  · exact Or.inr el42
  · exact Or.inl el43
  · exact Or.inl el44

end CFSG.LeanEval.Ore.M3B.H5

end
