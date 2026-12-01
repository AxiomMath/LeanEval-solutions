module

public import LeanEval.Ore.Sporadic.B.P5A.HS2CntKHS

public section

namespace CFSG.LeanEval.Ore.P5A

open CertificateChecks.KernelHS100 CFSG.KC.Enum CFSG.KS CFSG.KS.Raw CFSG.KC.Misc.ArrEnum
  CFSG.KC.Misc.ChainTail CFSG.RankThree.Native CFSG.Monster.B.Co2.Native CFSG.Monster.B.Co2
  CFSG.Monster.B.Mathieu CFSG.Certificates.Native

/-- packed representative of the outer class `8d` (order 8, `|C_HS:2|` = 64) -/
@[expose] def o8d_X : ℕ := 316569761492267842713731372408552228639778959505902395582919374189030525532292115564526289302752830940460606397507805515291801366032331353973378630189484661003490630611038525247148381579161221033945350652565249

@[expose] def o8d_rels : List (ℕ × ℕ × ℕ) := [(0, 1, 1), (2, 0, 1), (2, 1, 2), (4, 4, 4)]

theorem o8d_perm : permB 100 7 o8d_X = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
/-- `|C_P(x)| ≤ 32` -/
theorem cent_o8d : Nat.card (Subgroup.centralizer {permOfArr 100 (unpack 100 7 o8d_X)} ⊓ hs100P :
    Subgroup (Equiv.Perm (Fin 100))) ≤ 32 :=
  card_cent_hs100P_K o8d_perm (rels := o8d_rels) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

end CFSG.LeanEval.Ore.P5A
