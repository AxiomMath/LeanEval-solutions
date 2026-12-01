module

public import LeanEval.Ore.Sporadic.Th3B.Nc
public import LeanEval.Ore.Sporadic.ThD.Assemble

/-!
# Th, Ore: the 3B-chain non-conjugacy leaves from the `J`-level rank certificates

`Th3B.nc_9a_9b`, ..., `Th3B.nc_27a_27binv` (4413d43a, ranks of `rep - 1`) are about `thEquivJ.symm rep9a`, etc.
`Conc3B` says that `concEl` has the 3B-chain reps in slots `14 15 16` (9abc), `35 36` (27a, 27b) and
`37 = (27b)⁻¹` (27c := 27b⁻¹).  Under it the five ThD leaves `nc_9a_9b nc_9a_9c nc_9b_9c nc_27a_27b
nc_27a_27c` follow.  The wiring replaces the sorried leaves of `NonConj.lean` by
`nc_*_3B conc3B` once `Conc.lean` has those entries.
-/

public section

namespace CFSG.LeanEval.Ore.ThD

open CFSG.Sporadic.Th

theorem nc_of_conc {i j : Fin 48} (hi42 : i ≠ 42) (hi47 : i ≠ 47) (hj42 : j ≠ 42) (hj47 : j ≠ 47)
    {r s : ThG} (hr : concEl i = some r) (hs : concEl j = some s) (h : ¬ IsConj r s) :
    ¬ IsConj (reps i) (reps j) := by
  rw [reps_eq_reps0 i hi42 hi47, reps_eq_reps0 j hj42 hj47, reps0_of_concEl hr, reps0_of_concEl hs]
  exact h

/-- the 3B-chain entries of `concEl` -/
@[expose] def Conc3B : Prop :=
  concEl 14 = some (thEquivJ.symm CFSG.LeanEval.Ore.Th3B.rep9a) ∧
  concEl 15 = some (thEquivJ.symm CFSG.LeanEval.Ore.Th3B.rep9b) ∧
  concEl 16 = some (thEquivJ.symm CFSG.LeanEval.Ore.Th3B.rep9c) ∧
  concEl 35 = some (thEquivJ.symm CFSG.LeanEval.Ore.Th3B.rep27a) ∧
  concEl 36 = some (thEquivJ.symm CFSG.LeanEval.Ore.Th3B.rep27b) ∧
  concEl 37 = some (thEquivJ.symm CFSG.LeanEval.Ore.Th3B.rep27b)⁻¹

theorem nc_9a_9b_3B (h : Conc3B) : ¬ IsConj (reps 14) (reps 15) :=
  nc_of_conc (by decide) (by decide) (by decide) (by decide) h.1 h.2.1 CFSG.LeanEval.Ore.Th3B.nc_9a_9b

theorem nc_9a_9c_3B (h : Conc3B) : ¬ IsConj (reps 14) (reps 16) :=
  nc_of_conc (by decide) (by decide) (by decide) (by decide) h.1 h.2.2.1 CFSG.LeanEval.Ore.Th3B.nc_9a_9c

theorem nc_9b_9c_3B (h : Conc3B) : ¬ IsConj (reps 15) (reps 16) :=
  nc_of_conc (by decide) (by decide) (by decide) (by decide) h.2.1 h.2.2.1
    CFSG.LeanEval.Ore.Th3B.nc_9b_9c

theorem nc_27a_27b_3B (h : Conc3B) : ¬ IsConj (reps 35) (reps 36) :=
  nc_of_conc (by decide) (by decide) (by decide) (by decide) h.2.2.2.1 h.2.2.2.2.1
    CFSG.LeanEval.Ore.Th3B.nc_27a_27b

theorem nc_27a_27c_3B (h : Conc3B) : ¬ IsConj (reps 35) (reps 37) :=
  nc_of_conc (by decide) (by decide) (by decide) (by decide) h.2.2.2.1 h.2.2.2.2.2
    CFSG.LeanEval.Ore.Th3B.nc_27a_27binv

end CFSG.LeanEval.Ore.ThD
