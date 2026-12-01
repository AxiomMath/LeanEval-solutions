module

public import LeanEval.Ore.Sporadic.ThM.Inst24
public import LeanEval.Ore.Sporadic.ThM.NcInv
public import LeanEval.Ore.Sporadic.ThD.Rank
public import LeanEval.Ore.Sporadic.ThD.Bridge
import all Certificates.Kernel.Th.Max3
import all CFSG.Certificates.Kernel.Th.S.Data.M3_const
import all CFSG.Certificates.Kernel.Th.S.Data.Seed_const
import all CFSG.Certificates.Kernel.Th.S.Data.Sm_Sel
import all CFSG.Certificates.Kernel.Th.S.Data.Sm_const
import Certificates.Kernel.Th.Append

/-!
# Th, Ore: non-conjugacy of the classes 24a–24d

Transfers kernel-checked non-conjugacy statements in `J` to the native carrier of `Th` (ATLAS of Finite Groups).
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

@[expose] def Lw_r24a_r24b : List Gen := [Gen.x, Gen.y, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x, Gen.y, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x, Gen.y, Gen.y, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x]

theorem facts_nc_r24a_r24b : TE.Facts (ncPairs W_r24a W_r24b Lw_r24a_r24b) :=
  facts_of (ctx_of max3Data max3_ok max3_hA max3_hB) _ (by kernel_exact (Eq.refl true))

theorem nc_r24a_r24b : ¬ IsConj (wordProd W_r24a) (wordProd W_r24b) :=
  nc_inv_words W_r24a W_r24b Lw_r24a_r24b 6 (by have h := rep_pow_z W_r24a 24 [2, 3] mask_r24a facts_r24a; simpa using h) (by have h := rep_pow_z W_r24b 24 [2, 3] mask_r24b facts_r24b; simpa using h)
    ((ls_r24a.map List.formPerm).prod) (by decide +kernel)
    (Equiv.Perm.mem_alternatingGroup.2 (by decide +kernel))
    (altA2 ls_r24a 12 6 ((([[0, 3, 1, 7, 5, 2]] : List (List (Fin 9))).map List.formPerm).prod) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by norm_num))
    (orderOf_perm9 _ 6 (by norm_num) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (hne_of_facts facts_nc_r24a_r24b)

@[expose] def Lw_r24c_r24d : List Gen := [Gen.x, Gen.y, Gen.y, Gen.x, Gen.y, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x, Gen.y, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x]

theorem facts_nc_r24c_r24d : TE.Facts (ncPairs W_r24c W_r24d Lw_r24c_r24d) :=
  facts_of (ctx_of max3Data max3_ok max3_hA max3_hB) _ (by kernel_exact (Eq.refl true))

theorem nc_r24c_r24d : ¬ IsConj (wordProd W_r24c) (wordProd W_r24d) :=
  nc_inv_words W_r24c W_r24d Lw_r24c_r24d 12 (by have h := rep_pow_z W_r24c 24 [2, 3] mask_r24c facts_r24c; simpa using h) (by have h := rep_pow_z W_r24d 24 [2, 3] mask_r24d facts_r24d; simpa using h)
    ((ls_r24c.map List.formPerm).prod) (by decide +kernel)
    (Equiv.Perm.mem_alternatingGroup.2 (by decide +kernel))
    (altA2 ls_r24c 24 12 ((([[0, 7, 1, 4]] : List (List (Fin 9))).map List.formPerm).prod) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by norm_num))
    (orderOf_perm9 _ 12 (by norm_num) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (hne_of_facts facts_nc_r24c_r24d)

theorem nc_r24a_r24c : ¬ IsConj (wordProd W_r24a) (wordProd W_r24c) :=
  nc_cycle_ls W_r24a W_r24c (by have h := rep_pow_z W_r24a 24 [2, 3] mask_r24a facts_r24a; simpa using h) (by have h := rep_pow_z W_r24c 24 [2, 3] mask_r24c facts_r24c; simpa using h) ls_r24a ls_r24c
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem nc_r24a_r24d : ¬ IsConj (wordProd W_r24a) (wordProd W_r24d) :=
  nc_cycle_ls W_r24a W_r24d (by have h := rep_pow_z W_r24a 24 [2, 3] mask_r24a facts_r24a; simpa using h) (by have h := rep_pow_z W_r24d 24 [2, 3] mask_r24d facts_r24d; simpa using h) ls_r24a ls_r24d
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem nc_r24b_r24c : ¬ IsConj (wordProd W_r24b) (wordProd W_r24c) :=
  nc_cycle_ls W_r24b W_r24c (by have h := rep_pow_z W_r24b 24 [2, 3] mask_r24b facts_r24b; simpa using h) (by have h := rep_pow_z W_r24c 24 [2, 3] mask_r24c facts_r24c; simpa using h) ls_r24b ls_r24c
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem nc_r24b_r24d : ¬ IsConj (wordProd W_r24b) (wordProd W_r24d) :=
  nc_cycle_ls W_r24b W_r24d (by have h := rep_pow_z W_r24b 24 [2, 3] mask_r24b facts_r24b; simpa using h) (by have h := rep_pow_z W_r24d 24 [2, 3] mask_r24d facts_r24d; simpa using h) ls_r24b ls_r24d
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem ncG_r24a_r24b : ¬ IsConj r_r24a r_r24b :=
  ncG_of nc_r24a_r24b

theorem ncG_r24c_r24d : ¬ IsConj r_r24c r_r24d :=
  ncG_of nc_r24c_r24d

theorem ncG_r24a_r24c : ¬ IsConj r_r24a r_r24c :=
  ncG_of nc_r24a_r24c

theorem ncG_r24a_r24d : ¬ IsConj r_r24a r_r24d :=
  ncG_of nc_r24a_r24d

theorem ncG_r24b_r24c : ¬ IsConj r_r24b r_r24c :=
  ncG_of nc_r24b_r24c

theorem ncG_r24b_r24d : ¬ IsConj r_r24b r_r24d :=
  ncG_of nc_r24b_r24d

end CFSG.LeanEval.Ore.ThM
