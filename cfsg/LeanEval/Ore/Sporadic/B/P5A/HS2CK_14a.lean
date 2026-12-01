module

public import LeanEval.Ore.Sporadic.B.P5A.HS2CntKHS

public section

namespace CFSG.LeanEval.Ore.P5A

open CertificateChecks.KernelHS100 CFSG.KC.Enum CFSG.KS CFSG.KS.Raw CFSG.KC.Misc.ArrEnum
  CFSG.KC.Misc.ChainTail CFSG.RankThree.Native CFSG.Monster.B.Co2.Native CFSG.Monster.B.Co2
  CFSG.Monster.B.Mathieu CFSG.Certificates.Native

/-- packed representative of the outer class `14a` (order 14, `|C_HS:2|` = 14) -/
@[expose] def o14a_X : ℕ := 2559146315784530511959539599256201213168063895196105443149825073778216959919746835348598641722291803538680477442378725662495651287728939322540613944075121271400475546645246114587128224067718248194967674494823962

@[expose] def o14a_rels : List (ℕ × ℕ × ℕ) := [(0, 3, 2), (2, 0, 2), (2, 3, 4), (3, 2, 3)]

theorem o14a_perm : permB 100 7 o14a_X = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
/-- `|C_P(x)| ≤ 7` -/
theorem cent_o14a : Nat.card (Subgroup.centralizer {permOfArr 100 (unpack 100 7 o14a_X)} ⊓ hs100P :
    Subgroup (Equiv.Perm (Fin 100))) ≤ 7 :=
  card_cent_hs100P_K o14a_perm (rels := o14a_rels) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

end CFSG.LeanEval.Ore.P5A
