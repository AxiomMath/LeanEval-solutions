module

public import LeanEval.Ore.Sporadic.B.ExtraDK1
public import LeanEval.Ore.Sporadic.B.ExtraDK2

/-! B E1: all 60 classes; `hKB_all` from the Co2 export representative equation. -/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA CFSG.Blueprint
  CFSG.Blueprint.NativeSporadic CFSG.LeanEval.Ore.Co2M CFSG.LeanEval.Ore.Sporadic.Local

/-- For every index `i` of the 60 Co2 classes whose representative order is not a power of 2, the
corresponding certificate `KClass i` (assembled from the per-class certificates
`ExtraC*`/`ExtraD*`). -/
noncomputable def kAll : ∀ i : Fin 60, ¬ (∃ k : ℕ, co2RepOrder i = 2 ^ k) → KClass i := by
  intro i h
  rcases i with ⟨i, hi⟩
  interval_cases i
  · exact absurd ⟨0, by rfl⟩ h
  · exact kD1
  · exact kD2
  · exact absurd ⟨1, by rfl⟩ h
  · exact absurd ⟨2, by rfl⟩ h
  · exact absurd ⟨3, by rfl⟩ h
  · exact absurd ⟨4, by rfl⟩ h
  · exact absurd ⟨2, by rfl⟩ h
  · exact absurd ⟨1, by rfl⟩ h
  · exact absurd ⟨2, by rfl⟩ h
  · exact absurd ⟨3, by rfl⟩ h
  · exact absurd ⟨1, by rfl⟩ h
  · exact absurd ⟨3, by rfl⟩ h
  · exact kD13
  · exact kD14
  · exact kD15
  · exact kD16
  · exact kD17
  · exact kD18
  · exact kD19
  · exact kD20
  · exact kD21
  · exact kD22
  · exact kD23
  · exact kD24
  · exact kD25
  · exact kD26
  · exact kD27
  · exact kD28
  · exact absurd ⟨2, by rfl⟩ h
  · exact kD30
  · exact absurd ⟨2, by rfl⟩ h
  · exact absurd ⟨3, by rfl⟩ h
  · exact kD33
  · exact kD34
  · exact kD35
  · exact kD36
  · exact kD37
  · exact kD38
  · exact absurd ⟨3, by rfl⟩ h
  · exact absurd ⟨2, by rfl⟩ h
  · exact kD41
  · exact kD42
  · exact kD43
  · exact kD44
  · exact kD45
  · exact absurd ⟨2, by rfl⟩ h
  · exact kD47
  · exact kD48
  · exact kD49
  · exact kD50
  · exact kD51
  · exact kD52
  · exact kD53
  · exact kD54
  · exact absurd ⟨3, by rfl⟩ h
  · exact absurd ⟨4, by rfl⟩ h
  · exact kD57
  · exact kD58
  · exact kD59

/-- **E1 complete.** Every element of `KB` is a commutator of `B`. -/
theorem hKB_all (hrep : ∀ i : Fin 60, co2Rep i = evalWord (translate (co2RepWord i))) :
    ∀ g : CFSG.Monster.B.KB, (g : NativeSporadic.B) ∈ commutatorSet NativeSporadic.B :=
  hKB_final hrep kAll

end CFSG.LeanEval.Ore.Sporadic.B.Extra
