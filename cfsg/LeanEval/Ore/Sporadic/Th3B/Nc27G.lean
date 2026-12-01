module

public import LeanEval.Ore.Sporadic.Th3B.Nc27bc
public import LeanEval.Ore.Sporadic.ThD.Th36

/-!
# Th, 3B: `nc_27b_27c` in `Th` (`27c := (27b)⁻¹`)

`ThD.nc_27b_27c_G : ¬ IsConj r r⁻¹` for `r = thEquivJ.symm rep27b`.  With `concEl 36 = some r` and
`concEl 37 = some r⁻¹` this is the ThD statement `nc_27b_27c : ¬ IsConj (reps 36) (reps 37)`.
-/

public section

namespace CFSG.LeanEval.Ore.ThD

open CFSG.Blueprint.NativeSporadic CFSG.Sporadic.Th CFSG.Sporadic.Th.Max3

theorem nc_of_J' {x y : J} (h : ¬ IsConj x y) : ¬ IsConj (thEquivJ.symm x) (thEquivJ.symm y) := by
  intro hc
  obtain ⟨c, hc⟩ := isConj_iff.1 hc
  apply h
  refine isConj_iff.2 ⟨thEquivJ c, ?_⟩
  have := congrArg thEquivJ hc
  simpa using this

theorem nc_27b_27c_G : ¬ IsConj (thEquivJ.symm Th3B.rep27b) (thEquivJ.symm Th3B.rep27b)⁻¹ := by
  have := nc_of_J' Th3B.nc_27b_inv
  simpa [map_inv] using this

end CFSG.LeanEval.Ore.ThD
