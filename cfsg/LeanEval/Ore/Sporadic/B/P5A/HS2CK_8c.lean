module

public import LeanEval.Ore.Sporadic.B.P5A.HS2CntKHS

public section

namespace CFSG.LeanEval.Ore.P5A

open CertificateChecks.KernelHS100 CFSG.KC.Enum CFSG.KS CFSG.KS.Raw CFSG.KC.Misc.ArrEnum
  CFSG.KC.Misc.ChainTail CFSG.RankThree.Native CFSG.Monster.B.Co2.Native CFSG.Monster.B.Co2
  CFSG.Monster.B.Mathieu CFSG.Certificates.Native

/-- packed representative of the outer class `8c` (order 8, `|C_HS:2|` = 64) -/
@[expose] def o8c_X : ℕ := 2985918317782192152730828679677006034049536643976546455241970020199632574744427095741809440094843546744821087065297504854660179029717742383058802679686627777361057950668590183996677246390690624381857393310438749

@[expose] def o8c_rels : List (ℕ × ℕ × ℕ) := [(0, 0, 4), (0, 2, 3), (2, 0, 1), (2, 2, 4), (3, 1, 1)]

theorem o8c_perm : permB 100 7 o8c_X = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
/-- `|C_P(x)| ≤ 32` -/
theorem cent_o8c : Nat.card (Subgroup.centralizer {permOfArr 100 (unpack 100 7 o8c_X)} ⊓ hs100P :
    Subgroup (Equiv.Perm (Fin 100))) ≤ 32 :=
  card_cent_hs100P_K o8c_perm (rels := o8c_rels) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

end CFSG.LeanEval.Ore.P5A
