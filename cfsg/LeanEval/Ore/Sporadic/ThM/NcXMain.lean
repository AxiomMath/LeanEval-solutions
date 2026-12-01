module

public import LeanEval.Ore.Sporadic.ThM.NcXW
public import LeanEval.Ore.Sporadic.ThD.Rank
public import LeanEval.Ore.Sporadic.ThD.Bridge
public import LeanEval.Ore.Sporadic.ThM.NcXP_c12a_c12b
public import LeanEval.Ore.Sporadic.ThM.NcXP_c18a_c18b
public import LeanEval.Ore.Sporadic.ThM.NcXP_c36a_c36b
public import LeanEval.Ore.Sporadic.ThM.NcXP_c36a_c36c
public import LeanEval.Ore.Sporadic.ThM.NcXP_c36b_c36c
import all Certificates.Kernel.Th.Max3
import all CFSG.Certificates.Kernel.Th.S.Data.M3_const
import all CFSG.Certificates.Kernel.Th.S.Data.Seed_const
import all CFSG.Certificates.Kernel.Th.S.Data.Sm_Sel
import all CFSG.Certificates.Kernel.Th.S.Data.Sm_const
import Certificates.Kernel.Th.Append

/-!
# Th, Ore: non-conjugacy of class representatives in the native carrier

Transfers the `NcXP_*` non-conjugacy results (pairs among 12a/12b, 18a/18b, 36a–c) along `thEquivJ` to `¬ IsConj` statements in the native carrier of `Th`.
-/

public section

namespace CFSG.LeanEval.Ore.ThM

set_option maxRecDepth 100000

open CFSG.Sporadic.Th CFSG.Sporadic.Th.Max3 CFSG.Sporadic.Th.Native CFSG.KC.Th.Expr CertificateChecks.KernelTh
  CFSG.KC.Th CFSG.KC.Th.Spec CFSG.LeanEval.Ore.ThD

private theorem ncG_of {x y : J} (h : ¬ IsConj x y) :
    ¬ IsConj (thEquivJ.symm x : CFSG.Blueprint.NativeSporadic.Th) (thEquivJ.symm y) := by
  intro h'
  obtain ⟨c, hc⟩ := isConj_iff.1 h'
  apply h
  refine isConj_iff.2 ⟨thEquivJ c, ?_⟩
  have := congrArg thEquivJ hc
  simpa using this

theorem ncxG_c12a_c12b : ¬ IsConj (thEquivJ.symm (wordProd Wn_c12a) : CFSG.Blueprint.NativeSporadic.Th) (thEquivJ.symm (wordProd Wn_c12b)) :=
  ncG_of ncx_c12a_c12b

theorem ncxG_c18a_c18b : ¬ IsConj (thEquivJ.symm (wordProd Wn_c18a) : CFSG.Blueprint.NativeSporadic.Th) (thEquivJ.symm (wordProd Wn_c18b)) :=
  ncG_of ncx_c18a_c18b

theorem ncxG_c36a_c36b : ¬ IsConj (thEquivJ.symm (wordProd Wn_c36a) : CFSG.Blueprint.NativeSporadic.Th) (thEquivJ.symm (wordProd Wn_c36b)) :=
  ncG_of ncx_c36a_c36b

theorem ncxG_c36a_c36c : ¬ IsConj (thEquivJ.symm (wordProd Wn_c36a) : CFSG.Blueprint.NativeSporadic.Th) (thEquivJ.symm (wordProd Wn_c36c)) :=
  ncG_of ncx_c36a_c36c

theorem ncxG_c36b_c36c : ¬ IsConj (thEquivJ.symm (wordProd Wn_c36b) : CFSG.Blueprint.NativeSporadic.Th) (thEquivJ.symm (wordProd Wn_c36c)) :=
  ncG_of ncx_c36b_c36c

end CFSG.LeanEval.Ore.ThM
