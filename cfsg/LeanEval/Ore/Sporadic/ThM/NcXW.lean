module

public import LeanEval.Ore.Sporadic.ThM.NcMulti
public import LeanEval.Ore.Sporadic.ThD.Rank
public import LeanEval.Ore.Sporadic.ThD.Bridge
import all Certificates.Kernel.Th.Max3
import all CFSG.Certificates.Kernel.Th.S.Data.M3_const
import all CFSG.Certificates.Kernel.Th.S.Data.Seed_const
import all CFSG.Certificates.Kernel.Th.S.Data.Sm_Sel
import all CFSG.Certificates.Kernel.Th.S.Data.Sm_const
import Certificates.Kernel.Th.Append

/-!
# Th, Ore: words for non-conjugacy of 12a, 12b

Words `Wn_c12a`, `Wn_c12b` of order 12 in `M` with `z`-power facts, used to separate the classes 12a/12b of `Th` (ATLAS of Finite Groups).
-/

public section

namespace CFSG.LeanEval.Ore.ThM

set_option maxRecDepth 100000

open CFSG.Sporadic.Th CFSG.Sporadic.Th.Max3 CFSG.Sporadic.Th.Native CFSG.KC.Th.Expr CertificateChecks.KernelTh
  CFSG.KC.Th CFSG.KC.Th.Spec CFSG.LeanEval.Ore.ThD

@[expose] def Wn_c12a : List Gen := [Gen.x, Gen.x, Gen.x, Gen.y, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x, Gen.y, Gen.x, Gen.y, Gen.x, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x, Gen.x, Gen.x, Gen.x]
@[expose] def lsn_c12a : List (List (Fin 9)) := [[1, 3, 7], [4, 5, 8]]

theorem facts_pow_c12a : TE.Facts (powPairs Wn_c12a 6) :=
  facts_of (ctx_of max3Data max3_ok max3_hA max3_hB) _ (by kernel_exact (Eq.refl true))

theorem powz_c12a : wordProd Wn_c12a ^ 6 = z := powz_of_facts facts_pow_c12a

@[expose] def Wn_c12b : List Gen := [Gen.x, Gen.x, Gen.x, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x, Gen.y, Gen.y, Gen.y, Gen.x, Gen.y, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x, Gen.x, Gen.x]
@[expose] def lsn_c12b : List (List (Fin 9)) := [[1, 7, 3], [4, 8, 5]]

theorem facts_pow_c12b : TE.Facts (powPairs Wn_c12b 6) :=
  facts_of (ctx_of max3Data max3_ok max3_hA max3_hB) _ (by kernel_exact (Eq.refl true))

theorem powz_c12b : wordProd Wn_c12b ^ 6 = z := powz_of_facts facts_pow_c12b

@[expose] def Wn_c18a : List Gen := [Gen.x, Gen.x, Gen.x, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x, Gen.y, Gen.y, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x, Gen.x, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x]
@[expose] def lsn_c18a : List (List (Fin 9)) := [[0, 3, 4, 5, 2, 1, 7, 8, 6]]

theorem facts_pow_c18a : TE.Facts (powPairs Wn_c18a 9) :=
  facts_of (ctx_of max3Data max3_ok max3_hA max3_hB) _ (by kernel_exact (Eq.refl true))

theorem powz_c18a : wordProd Wn_c18a ^ 9 = z := powz_of_facts facts_pow_c18a

@[expose] def Wn_c18b : List Gen := [Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x, Gen.x, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x, Gen.x, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x, Gen.x, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x, Gen.x]
@[expose] def lsn_c18b : List (List (Fin 9)) := [[0, 6, 4, 3, 7, 2, 1, 5, 8]]

theorem facts_pow_c18b : TE.Facts (powPairs Wn_c18b 9) :=
  facts_of (ctx_of max3Data max3_ok max3_hA max3_hB) _ (by kernel_exact (Eq.refl true))

theorem powz_c18b : wordProd Wn_c18b ^ 9 = z := powz_of_facts facts_pow_c18b

@[expose] def Wn_c36a : List Gen := [Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y]
@[expose] def lsn_c36a : List (List (Fin 9)) := [[0, 8, 7, 3, 1, 6, 4, 2, 5]]

theorem facts_pow_c36a : TE.Facts (powPairs Wn_c36a 18) :=
  facts_of (ctx_of max3Data max3_ok max3_hA max3_hB) _ (by kernel_exact (Eq.refl true))

theorem powz_c36a : wordProd Wn_c36a ^ 18 = z := powz_of_facts facts_pow_c36a

@[expose] def Wn_c36b : List Gen := [Gen.y, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y]
@[expose] def lsn_c36b : List (List (Fin 9)) := [[0, 1, 3, 4, 5, 7, 8, 2, 6]]

theorem facts_pow_c36b : TE.Facts (powPairs Wn_c36b 18) :=
  facts_of (ctx_of max3Data max3_ok max3_hA max3_hB) _ (by kernel_exact (Eq.refl true))

theorem powz_c36b : wordProd Wn_c36b ^ 18 = z := powz_of_facts facts_pow_c36b

@[expose] def Wn_c36c : List Gen := [Gen.y, Gen.y, Gen.y, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x, Gen.y, Gen.x, Gen.y, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y]
@[expose] def lsn_c36c : List (List (Fin 9)) := [[0, 6, 2, 8, 7, 5, 4, 3, 1]]

theorem facts_pow_c36c : TE.Facts (powPairs Wn_c36c 18) :=
  facts_of (ctx_of max3Data max3_ok max3_hA max3_hB) _ (by kernel_exact (Eq.refl true))

theorem powz_c36c : wordProd Wn_c36c ^ 18 = z := powz_of_facts facts_pow_c36c

end CFSG.LeanEval.Ore.ThM
