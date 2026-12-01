module

public import LeanEval.Ore.Sporadic.B.P5A.HS2CntKHS

public section

namespace CFSG.LeanEval.Ore.P5A

open CertificateChecks.KernelHS100 CFSG.KC.Enum CFSG.KS CFSG.KS.Raw CFSG.KC.Misc.ArrEnum
  CFSG.KC.Misc.ChainTail CFSG.RankThree.Native CFSG.Monster.B.Co2.Native CFSG.Monster.B.Co2
  CFSG.Monster.B.Mathieu CFSG.Certificates.Native

/-- packed representative of the outer class `12b` (order 12, `|C_HS:2|` = 24) -/
@[expose] def o12b_X : ℕ := 2055613472173299413784489175450977176236331634375734433231650467350471806555353757076456764954801124213718738377582787139969714831213128222508396323239478473925580334046405236107431181818978684488499196956038587

@[expose] def o12b_rels : List (ℕ × ℕ × ℕ) := [(1, 0, 4), (3, 1, 2), (4, 4, 4)]

theorem o12b_perm : permB 100 7 o12b_X = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
/-- `|C_P(x)| ≤ 12` -/
theorem cent_o12b : Nat.card (Subgroup.centralizer {permOfArr 100 (unpack 100 7 o12b_X)} ⊓ hs100P :
    Subgroup (Equiv.Perm (Fin 100))) ≤ 12 :=
  card_cent_hs100P_K o12b_perm (rels := o12b_rels) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

end CFSG.LeanEval.Ore.P5A
