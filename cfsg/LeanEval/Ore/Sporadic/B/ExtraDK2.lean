module

public import LeanEval.Ore.Sporadic.B.WireKB
public import LeanEval.Ore.Sporadic.B.ExtraD35
public import LeanEval.Ore.Sporadic.B.ExtraD35Conj
public import LeanEval.Ore.Sporadic.B.ExtraD36
public import LeanEval.Ore.Sporadic.B.ExtraD36Conj
public import LeanEval.Ore.Sporadic.B.ExtraD37
public import LeanEval.Ore.Sporadic.B.ExtraD37Conj
public import LeanEval.Ore.Sporadic.B.ExtraD38
public import LeanEval.Ore.Sporadic.B.ExtraD38Conj
public import LeanEval.Ore.Sporadic.B.ExtraD41
public import LeanEval.Ore.Sporadic.B.ExtraD41Conj
public import LeanEval.Ore.Sporadic.B.ExtraD42
public import LeanEval.Ore.Sporadic.B.ExtraD42Conj
public import LeanEval.Ore.Sporadic.B.ExtraD43
public import LeanEval.Ore.Sporadic.B.ExtraD43Conj
public import LeanEval.Ore.Sporadic.B.ExtraD44
public import LeanEval.Ore.Sporadic.B.ExtraD44Conj
public import LeanEval.Ore.Sporadic.B.ExtraD45
public import LeanEval.Ore.Sporadic.B.ExtraD45Conj
public import LeanEval.Ore.Sporadic.B.ExtraD47
public import LeanEval.Ore.Sporadic.B.ExtraD47Conj
public import LeanEval.Ore.Sporadic.B.ExtraD48
public import LeanEval.Ore.Sporadic.B.ExtraD48Conj
public import LeanEval.Ore.Sporadic.B.ExtraD49
public import LeanEval.Ore.Sporadic.B.ExtraD49Conj
public import LeanEval.Ore.Sporadic.B.ExtraD50
public import LeanEval.Ore.Sporadic.B.ExtraD50Conj
public import LeanEval.Ore.Sporadic.B.ExtraD51
public import LeanEval.Ore.Sporadic.B.ExtraD51Conj
public import LeanEval.Ore.Sporadic.B.ExtraD52
public import LeanEval.Ore.Sporadic.B.ExtraD52Conj
public import LeanEval.Ore.Sporadic.B.ExtraD53
public import LeanEval.Ore.Sporadic.B.ExtraD53Conj
public import LeanEval.Ore.Sporadic.B.ExtraD54
public import LeanEval.Ore.Sporadic.B.ExtraD54Conj
public import LeanEval.Ore.Sporadic.B.ExtraD57
public import LeanEval.Ore.Sporadic.B.ExtraD57Conj
public import LeanEval.Ore.Sporadic.B.ExtraD58
public import LeanEval.Ore.Sporadic.B.ExtraD58Conj
public import LeanEval.Ore.Sporadic.B.ExtraD59
public import LeanEval.Ore.Sporadic.B.ExtraD59Conj

/-! B E1: `KClass` instances for 21 of the non-2-power classes (part 2). -/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA CFSG.Blueprint
  CFSG.Blueprint.NativeSporadic CFSG.LeanEval.Ore.Co2M CFSG.LeanEval.Ore.Sporadic.Local

/-- `KClass` data for the Co2 class 35 -/
noncomputable def kD35 : KClass ⟨35, by norm_num⟩ where
  x := D35.x
  y := D35.y
  covered := D35.covered
  hconj := by
    refine ⟨eval_mem_KB _, ?_⟩
    have h := D35.theta_conj
    have e : D35.repW = translate (co2RepWord ⟨35, by norm_num⟩) := by decide +kernel
    rw [e] at h
    exact h

/-- `KClass` data for the Co2 class 36 -/
noncomputable def kD36 : KClass ⟨36, by norm_num⟩ where
  x := D36.x
  y := D36.y
  covered := D36.covered
  hconj := by
    refine ⟨eval_mem_KB _, ?_⟩
    have h := D36.theta_conj
    have e : D36.repW = translate (co2RepWord ⟨36, by norm_num⟩) := by decide +kernel
    rw [e] at h
    exact h

/-- `KClass` data for the Co2 class 37 -/
noncomputable def kD37 : KClass ⟨37, by norm_num⟩ where
  x := D37.x
  y := D37.y
  covered := D37.covered
  hconj := by
    refine ⟨eval_mem_KB _, ?_⟩
    have h := D37.theta_conj
    have e : D37.repW = translate (co2RepWord ⟨37, by norm_num⟩) := by decide +kernel
    rw [e] at h
    exact h

/-- `KClass` data for the Co2 class 38 -/
noncomputable def kD38 : KClass ⟨38, by norm_num⟩ where
  x := D38.x
  y := D38.y
  covered := D38.covered
  hconj := by
    refine ⟨eval_mem_KB _, ?_⟩
    have h := D38.theta_conj
    have e : D38.repW = translate (co2RepWord ⟨38, by norm_num⟩) := by decide +kernel
    rw [e] at h
    exact h

/-- `KClass` data for the Co2 class 41 -/
noncomputable def kD41 : KClass ⟨41, by norm_num⟩ where
  x := D41.x
  y := D41.y
  covered := D41.covered
  hconj := by
    refine ⟨eval_mem_KB _, ?_⟩
    have h := D41.theta_conj
    have e : D41.repW = translate (co2RepWord ⟨41, by norm_num⟩) := by decide +kernel
    rw [e] at h
    exact h

/-- `KClass` data for the Co2 class 42 -/
noncomputable def kD42 : KClass ⟨42, by norm_num⟩ where
  x := D42.x
  y := D42.y
  covered := D42.covered
  hconj := by
    refine ⟨eval_mem_KB _, ?_⟩
    have h := D42.theta_conj
    have e : D42.repW = translate (co2RepWord ⟨42, by norm_num⟩) := by decide +kernel
    rw [e] at h
    exact h

/-- `KClass` data for the Co2 class 43 -/
noncomputable def kD43 : KClass ⟨43, by norm_num⟩ where
  x := D43.x
  y := D43.y
  covered := D43.covered
  hconj := by
    refine ⟨eval_mem_KB _, ?_⟩
    have h := D43.theta_conj
    have e : D43.repW = translate (co2RepWord ⟨43, by norm_num⟩) := by decide +kernel
    rw [e] at h
    exact h

/-- `KClass` data for the Co2 class 44 -/
noncomputable def kD44 : KClass ⟨44, by norm_num⟩ where
  x := D44.x
  y := D44.y
  covered := D44.covered
  hconj := by
    refine ⟨eval_mem_KB _, ?_⟩
    have h := D44.theta_conj
    have e : D44.repW = translate (co2RepWord ⟨44, by norm_num⟩) := by decide +kernel
    rw [e] at h
    exact h

/-- `KClass` data for the Co2 class 45 -/
noncomputable def kD45 : KClass ⟨45, by norm_num⟩ where
  x := D45.x
  y := D45.y
  covered := D45.covered
  hconj := by
    refine ⟨eval_mem_KB _, ?_⟩
    have h := D45.theta_conj
    have e : D45.repW = translate (co2RepWord ⟨45, by norm_num⟩) := by decide +kernel
    rw [e] at h
    exact h

/-- `KClass` data for the Co2 class 47 -/
noncomputable def kD47 : KClass ⟨47, by norm_num⟩ where
  x := D47.x
  y := D47.y
  covered := D47.covered
  hconj := by
    refine ⟨eval_mem_KB _, ?_⟩
    have h := D47.theta_conj
    have e : D47.repW = translate (co2RepWord ⟨47, by norm_num⟩) := by decide +kernel
    rw [e] at h
    exact h

/-- `KClass` data for the Co2 class 48 -/
noncomputable def kD48 : KClass ⟨48, by norm_num⟩ where
  x := D48.x
  y := D48.y
  covered := D48.covered
  hconj := by
    refine ⟨eval_mem_KB _, ?_⟩
    have h := D48.theta_conj
    have e : D48.repW = translate (co2RepWord ⟨48, by norm_num⟩) := by decide +kernel
    rw [e] at h
    exact h

/-- `KClass` data for the Co2 class 49 -/
noncomputable def kD49 : KClass ⟨49, by norm_num⟩ where
  x := D49.x
  y := D49.y
  covered := D49.covered
  hconj := by
    refine ⟨eval_mem_KB _, ?_⟩
    have h := D49.theta_conj
    have e : D49.repW = translate (co2RepWord ⟨49, by norm_num⟩) := by decide +kernel
    rw [e] at h
    exact h

/-- `KClass` data for the Co2 class 50 -/
noncomputable def kD50 : KClass ⟨50, by norm_num⟩ where
  x := D50.x
  y := D50.y
  covered := D50.covered
  hconj := by
    refine ⟨eval_mem_KB _, ?_⟩
    have h := D50.theta_conj
    have e : D50.repW = translate (co2RepWord ⟨50, by norm_num⟩) := by decide +kernel
    rw [e] at h
    exact h

/-- `KClass` data for the Co2 class 51 -/
noncomputable def kD51 : KClass ⟨51, by norm_num⟩ where
  x := D51.x
  y := D51.y
  covered := D51.covered
  hconj := by
    refine ⟨eval_mem_KB _, ?_⟩
    have h := D51.theta_conj
    have e : D51.repW = translate (co2RepWord ⟨51, by norm_num⟩) := by decide +kernel
    rw [e] at h
    exact h

/-- `KClass` data for the Co2 class 52 -/
noncomputable def kD52 : KClass ⟨52, by norm_num⟩ where
  x := D52.x
  y := D52.y
  covered := D52.covered
  hconj := by
    refine ⟨eval_mem_KB _, ?_⟩
    have h := D52.theta_conj
    have e : D52.repW = translate (co2RepWord ⟨52, by norm_num⟩) := by decide +kernel
    rw [e] at h
    exact h

/-- `KClass` data for the Co2 class 53 -/
noncomputable def kD53 : KClass ⟨53, by norm_num⟩ where
  x := D53.x
  y := D53.y
  covered := D53.covered
  hconj := by
    refine ⟨eval_mem_KB _, ?_⟩
    have h := D53.theta_conj
    have e : D53.repW = translate (co2RepWord ⟨53, by norm_num⟩) := by decide +kernel
    rw [e] at h
    exact h

/-- `KClass` data for the Co2 class 54 -/
noncomputable def kD54 : KClass ⟨54, by norm_num⟩ where
  x := D54.x
  y := D54.y
  covered := D54.covered
  hconj := by
    refine ⟨eval_mem_KB _, ?_⟩
    have h := D54.theta_conj
    have e : D54.repW = translate (co2RepWord ⟨54, by norm_num⟩) := by decide +kernel
    rw [e] at h
    exact h

/-- `KClass` data for the Co2 class 57 -/
noncomputable def kD57 : KClass ⟨57, by norm_num⟩ where
  x := D57.x
  y := D57.y
  covered := D57.covered
  hconj := by
    refine ⟨eval_mem_KB _, ?_⟩
    have h := D57.theta_conj
    have e : D57.repW = translate (co2RepWord ⟨57, by norm_num⟩) := by decide +kernel
    rw [e] at h
    exact h

/-- `KClass` data for the Co2 class 58 -/
noncomputable def kD58 : KClass ⟨58, by norm_num⟩ where
  x := D58.x
  y := D58.y
  covered := D58.covered
  hconj := by
    refine ⟨eval_mem_KB _, ?_⟩
    have h := D58.theta_conj
    have e : D58.repW = translate (co2RepWord ⟨58, by norm_num⟩) := by decide +kernel
    rw [e] at h
    exact h

/-- `KClass` data for the Co2 class 59 -/
noncomputable def kD59 : KClass ⟨59, by norm_num⟩ where
  x := D59.x
  y := D59.y
  covered := D59.covered
  hconj := by
    refine ⟨eval_mem_KB _, ?_⟩
    have h := D59.theta_conj
    have e : D59.repW = translate (co2RepWord ⟨59, by norm_num⟩) := by decide +kernel
    rw [e] at h
    exact h

end CFSG.LeanEval.Ore.Sporadic.B.Extra
