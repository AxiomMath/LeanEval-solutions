module

public import LeanEval.Ore.Sporadic.ThM.NcXW
public import LeanEval.Ore.Sporadic.ThD.Rank
public import LeanEval.Ore.Sporadic.ThD.Bridge
import all Certificates.Kernel.Th.Max3
import all CFSG.Certificates.Kernel.Th.S.Data.M3_const
import all CFSG.Certificates.Kernel.Th.S.Data.Seed_const
import all CFSG.Certificates.Kernel.Th.S.Data.Sm_Sel
import all CFSG.Certificates.Kernel.Th.S.Data.Sm_const
import Certificates.Kernel.Th.Append

/-!
# Th, Ore: non-conjugacy facts (kernel-checked chunk)

Machine-generated chunk of the kernel-checked matrix facts for the commutator word `Lw` used to separate the two named classes of `Th` (ATLAS of Finite Groups); the generating script is not kept under `tools/`.
-/

public section

namespace CFSG.LeanEval.Ore.ThM

set_option maxRecDepth 100000

open CFSG.Sporadic.Th CFSG.Sporadic.Th.Max3 CFSG.Sporadic.Th.Native CFSG.KC.Th.Expr CertificateChecks.KernelTh
  CFSG.KC.Th CFSG.KC.Th.Spec CFSG.LeanEval.Ore.ThD

@[expose] def Lw_c12a_c12b_7 : List Gen := [Gen.x, Gen.y, Gen.y, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x]

theorem facts_nc_c12a_c12b_7 : TE.Facts (ncPairs Wn_c12a Wn_c12b Lw_c12a_c12b_7) :=
  facts_of (ctx_of max3Data max3_ok max3_hA max3_hB) _ (by kernel_exact (Eq.refl true))

end CFSG.LeanEval.Ore.ThM
