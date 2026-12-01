module

public import LeanEval.Ore.Sporadic.B.WireKB
public import LeanEval.Ore.Sporadic.B.ExtraD1
public import LeanEval.Ore.Sporadic.B.ExtraD1Conj
public import LeanEval.Ore.Sporadic.B.ExtraD2
public import LeanEval.Ore.Sporadic.B.ExtraD2Conj
public import LeanEval.Ore.Sporadic.B.ExtraD13
public import LeanEval.Ore.Sporadic.B.ExtraD13Conj
public import LeanEval.Ore.Sporadic.B.ExtraD14
public import LeanEval.Ore.Sporadic.B.ExtraD14Conj
public import LeanEval.Ore.Sporadic.B.ExtraD15
public import LeanEval.Ore.Sporadic.B.ExtraD15Conj
public import LeanEval.Ore.Sporadic.B.ExtraD16
public import LeanEval.Ore.Sporadic.B.ExtraD16Conj
public import LeanEval.Ore.Sporadic.B.ExtraD17
public import LeanEval.Ore.Sporadic.B.ExtraD17Conj
public import LeanEval.Ore.Sporadic.B.ExtraD18
public import LeanEval.Ore.Sporadic.B.ExtraD18Conj
public import LeanEval.Ore.Sporadic.B.ExtraD19
public import LeanEval.Ore.Sporadic.B.ExtraD19Conj
public import LeanEval.Ore.Sporadic.B.ExtraD20
public import LeanEval.Ore.Sporadic.B.ExtraD20Conj
public import LeanEval.Ore.Sporadic.B.ExtraD21
public import LeanEval.Ore.Sporadic.B.ExtraD21Conj
public import LeanEval.Ore.Sporadic.B.ExtraD22
public import LeanEval.Ore.Sporadic.B.ExtraD22Conj
public import LeanEval.Ore.Sporadic.B.ExtraD23
public import LeanEval.Ore.Sporadic.B.ExtraD23Conj
public import LeanEval.Ore.Sporadic.B.ExtraD24
public import LeanEval.Ore.Sporadic.B.ExtraD24Conj
public import LeanEval.Ore.Sporadic.B.ExtraD25
public import LeanEval.Ore.Sporadic.B.ExtraD25Conj
public import LeanEval.Ore.Sporadic.B.ExtraD26
public import LeanEval.Ore.Sporadic.B.ExtraD26Conj
public import LeanEval.Ore.Sporadic.B.ExtraD27
public import LeanEval.Ore.Sporadic.B.ExtraD27Conj
public import LeanEval.Ore.Sporadic.B.ExtraD28
public import LeanEval.Ore.Sporadic.B.ExtraD28Conj
public import LeanEval.Ore.Sporadic.B.ExtraD30
public import LeanEval.Ore.Sporadic.B.ExtraD30Conj
public import LeanEval.Ore.Sporadic.B.ExtraD33
public import LeanEval.Ore.Sporadic.B.ExtraD33Conj
public import LeanEval.Ore.Sporadic.B.ExtraD34
public import LeanEval.Ore.Sporadic.B.ExtraD34Conj

/-! B E1: `KClass` instances for 21 of the non-2-power classes (part 1). -/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA CFSG.Blueprint
  CFSG.Blueprint.NativeSporadic CFSG.LeanEval.Ore.Co2M CFSG.LeanEval.Ore.Sporadic.Local

/-- `KClass` data for the Co2 class 1 -/
noncomputable def kD1 : KClass ⟨1, by norm_num⟩ where
  x := D1.x
  y := D1.y
  covered := D1.covered
  hconj := by
    refine ⟨eval_mem_KB _, ?_⟩
    have h := D1.theta_conj
    have e : D1.repW = translate (co2RepWord ⟨1, by norm_num⟩) := by decide +kernel
    rw [e] at h
    exact h

/-- `KClass` data for the Co2 class 2 -/
noncomputable def kD2 : KClass ⟨2, by norm_num⟩ where
  x := D2.x
  y := D2.y
  covered := D2.covered
  hconj := by
    refine ⟨eval_mem_KB _, ?_⟩
    have h := D2.theta_conj
    have e : D2.repW = translate (co2RepWord ⟨2, by norm_num⟩) := by decide +kernel
    rw [e] at h
    exact h

/-- `KClass` data for the Co2 class 13 -/
noncomputable def kD13 : KClass ⟨13, by norm_num⟩ where
  x := D13.x
  y := D13.y
  covered := D13.covered
  hconj := by
    refine ⟨eval_mem_KB _, ?_⟩
    have h := D13.theta_conj
    have e : D13.repW = translate (co2RepWord ⟨13, by norm_num⟩) := by decide +kernel
    rw [e] at h
    exact h

/-- `KClass` data for the Co2 class 14 -/
noncomputable def kD14 : KClass ⟨14, by norm_num⟩ where
  x := D14.x
  y := D14.y
  covered := D14.covered
  hconj := by
    refine ⟨eval_mem_KB _, ?_⟩
    have h := D14.theta_conj
    have e : D14.repW = translate (co2RepWord ⟨14, by norm_num⟩) := by decide +kernel
    rw [e] at h
    exact h

/-- `KClass` data for the Co2 class 15 -/
noncomputable def kD15 : KClass ⟨15, by norm_num⟩ where
  x := D15.x
  y := D15.y
  covered := D15.covered
  hconj := by
    refine ⟨eval_mem_KB _, ?_⟩
    have h := D15.theta_conj
    have e : D15.repW = translate (co2RepWord ⟨15, by norm_num⟩) := by decide +kernel
    rw [e] at h
    exact h

/-- `KClass` data for the Co2 class 16 -/
noncomputable def kD16 : KClass ⟨16, by norm_num⟩ where
  x := D16.x
  y := D16.y
  covered := D16.covered
  hconj := by
    refine ⟨eval_mem_KB _, ?_⟩
    have h := D16.theta_conj
    have e : D16.repW = translate (co2RepWord ⟨16, by norm_num⟩) := by decide +kernel
    rw [e] at h
    exact h

/-- `KClass` data for the Co2 class 17 -/
noncomputable def kD17 : KClass ⟨17, by norm_num⟩ where
  x := D17.x
  y := D17.y
  covered := D17.covered
  hconj := by
    refine ⟨eval_mem_KB _, ?_⟩
    have h := D17.theta_conj
    have e : D17.repW = translate (co2RepWord ⟨17, by norm_num⟩) := by decide +kernel
    rw [e] at h
    exact h

/-- `KClass` data for the Co2 class 18 -/
noncomputable def kD18 : KClass ⟨18, by norm_num⟩ where
  x := D18.x
  y := D18.y
  covered := D18.covered
  hconj := by
    refine ⟨eval_mem_KB _, ?_⟩
    have h := D18.theta_conj
    have e : D18.repW = translate (co2RepWord ⟨18, by norm_num⟩) := by decide +kernel
    rw [e] at h
    exact h

/-- `KClass` data for the Co2 class 19 -/
noncomputable def kD19 : KClass ⟨19, by norm_num⟩ where
  x := D19.x
  y := D19.y
  covered := D19.covered
  hconj := by
    refine ⟨eval_mem_KB _, ?_⟩
    have h := D19.theta_conj
    have e : D19.repW = translate (co2RepWord ⟨19, by norm_num⟩) := by decide +kernel
    rw [e] at h
    exact h

/-- `KClass` data for the Co2 class 20 -/
noncomputable def kD20 : KClass ⟨20, by norm_num⟩ where
  x := D20.x
  y := D20.y
  covered := D20.covered
  hconj := by
    refine ⟨eval_mem_KB _, ?_⟩
    have h := D20.theta_conj
    have e : D20.repW = translate (co2RepWord ⟨20, by norm_num⟩) := by decide +kernel
    rw [e] at h
    exact h

/-- `KClass` data for the Co2 class 21 -/
noncomputable def kD21 : KClass ⟨21, by norm_num⟩ where
  x := D21.x
  y := D21.y
  covered := D21.covered
  hconj := by
    refine ⟨eval_mem_KB _, ?_⟩
    have h := D21.theta_conj
    have e : D21.repW = translate (co2RepWord ⟨21, by norm_num⟩) := by decide +kernel
    rw [e] at h
    exact h

/-- `KClass` data for the Co2 class 22 -/
noncomputable def kD22 : KClass ⟨22, by norm_num⟩ where
  x := D22.x
  y := D22.y
  covered := D22.covered
  hconj := by
    refine ⟨eval_mem_KB _, ?_⟩
    have h := D22.theta_conj
    have e : D22.repW = translate (co2RepWord ⟨22, by norm_num⟩) := by decide +kernel
    rw [e] at h
    exact h

/-- `KClass` data for the Co2 class 23 -/
noncomputable def kD23 : KClass ⟨23, by norm_num⟩ where
  x := D23.x
  y := D23.y
  covered := D23.covered
  hconj := by
    refine ⟨eval_mem_KB _, ?_⟩
    have h := D23.theta_conj
    have e : D23.repW = translate (co2RepWord ⟨23, by norm_num⟩) := by decide +kernel
    rw [e] at h
    exact h

/-- `KClass` data for the Co2 class 24 -/
noncomputable def kD24 : KClass ⟨24, by norm_num⟩ where
  x := D24.x
  y := D24.y
  covered := D24.covered
  hconj := by
    refine ⟨eval_mem_KB _, ?_⟩
    have h := D24.theta_conj
    have e : D24.repW = translate (co2RepWord ⟨24, by norm_num⟩) := by decide +kernel
    rw [e] at h
    exact h

/-- `KClass` data for the Co2 class 25 -/
noncomputable def kD25 : KClass ⟨25, by norm_num⟩ where
  x := D25.x
  y := D25.y
  covered := D25.covered
  hconj := by
    refine ⟨eval_mem_KB _, ?_⟩
    have h := D25.theta_conj
    have e : D25.repW = translate (co2RepWord ⟨25, by norm_num⟩) := by decide +kernel
    rw [e] at h
    exact h

/-- `KClass` data for the Co2 class 26 -/
noncomputable def kD26 : KClass ⟨26, by norm_num⟩ where
  x := D26.x
  y := D26.y
  covered := D26.covered
  hconj := by
    refine ⟨eval_mem_KB _, ?_⟩
    have h := D26.theta_conj
    have e : D26.repW = translate (co2RepWord ⟨26, by norm_num⟩) := by decide +kernel
    rw [e] at h
    exact h

/-- `KClass` data for the Co2 class 27 -/
noncomputable def kD27 : KClass ⟨27, by norm_num⟩ where
  x := D27.x
  y := D27.y
  covered := D27.covered
  hconj := by
    refine ⟨eval_mem_KB _, ?_⟩
    have h := D27.theta_conj
    have e : D27.repW = translate (co2RepWord ⟨27, by norm_num⟩) := by decide +kernel
    rw [e] at h
    exact h

/-- `KClass` data for the Co2 class 28 -/
noncomputable def kD28 : KClass ⟨28, by norm_num⟩ where
  x := D28.x
  y := D28.y
  covered := D28.covered
  hconj := by
    refine ⟨eval_mem_KB _, ?_⟩
    have h := D28.theta_conj
    have e : D28.repW = translate (co2RepWord ⟨28, by norm_num⟩) := by decide +kernel
    rw [e] at h
    exact h

/-- `KClass` data for the Co2 class 30 -/
noncomputable def kD30 : KClass ⟨30, by norm_num⟩ where
  x := D30.x
  y := D30.y
  covered := D30.covered
  hconj := by
    refine ⟨eval_mem_KB _, ?_⟩
    have h := D30.theta_conj
    have e : D30.repW = translate (co2RepWord ⟨30, by norm_num⟩) := by decide +kernel
    rw [e] at h
    exact h

/-- `KClass` data for the Co2 class 33 -/
noncomputable def kD33 : KClass ⟨33, by norm_num⟩ where
  x := D33.x
  y := D33.y
  covered := D33.covered
  hconj := by
    refine ⟨eval_mem_KB _, ?_⟩
    have h := D33.theta_conj
    have e : D33.repW = translate (co2RepWord ⟨33, by norm_num⟩) := by decide +kernel
    rw [e] at h
    exact h

/-- `KClass` data for the Co2 class 34 -/
noncomputable def kD34 : KClass ⟨34, by norm_num⟩ where
  x := D34.x
  y := D34.y
  covered := D34.covered
  hconj := by
    refine ⟨eval_mem_KB _, ?_⟩
    have h := D34.theta_conj
    have e : D34.repW = translate (co2RepWord ⟨34, by norm_num⟩) := by decide +kernel
    rw [e] at h
    exact h

end CFSG.LeanEval.Ore.Sporadic.B.Extra
