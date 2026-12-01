module

public import LeanEval.Ore.Sporadic.B.P5A.HS2TransKHS
public import LeanEval.Ore.Sporadic.B.P5A.HS2CK_20c
public import LeanEval.Ore.Sporadic.B.P5A.HS2CK_20d

/-!
# No transporter in `hs100P` from `20c` to `20d`
-/

public section

namespace CFSG.LeanEval.Ore.P5A

open CertificateChecks.KernelHS100 CFSG.KC.Enum CFSG.KS CFSG.KS.Raw CFSG.KC.Misc.ArrEnum
  CFSG.KC.Misc.ChainTail CFSG.RankThree.Native CFSG.Monster.B.Co2.Native CFSG.Monster.B.Co2
  CFSG.Monster.B.Mathieu CFSG.Certificates.Native

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem no_trans_hs100P_20c_20d : ∀ p ∈ hs100P,
    p * permOfArr 100 (unpack 100 7 o20c_X) ≠ permOfArr 100 (unpack 100 7 o20d_X) * p :=
  no_transporter_hs100P o20c_perm o20d_perm (rels := o20c_rels) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

end CFSG.LeanEval.Ore.P5A
