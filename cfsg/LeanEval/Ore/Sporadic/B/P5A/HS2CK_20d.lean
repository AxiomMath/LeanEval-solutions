module

public import LeanEval.Ore.Sporadic.B.P5A.HS2CntKHS

public section

namespace CFSG.LeanEval.Ore.P5A

open CertificateChecks.KernelHS100 CFSG.KC.Enum CFSG.KS CFSG.KS.Raw CFSG.KC.Misc.ArrEnum
  CFSG.KC.Misc.ChainTail CFSG.RankThree.Native CFSG.Monster.B.Co2.Native CFSG.Monster.B.Co2
  CFSG.Monster.B.Mathieu CFSG.Certificates.Native

/-- packed representative of the outer class `20d` (order 20, `|C_HS:2|` = 20) -/
@[expose] def o20d_X : ℕ := 3064335095568046770871834214987525337242002076270295534360984168013719207770466823635959254996789876115865604183548421788646588064465161166407832209602516927460196927514724026739087253221843393459760364799886155

@[expose] def o20d_rels : List (ℕ × ℕ × ℕ) := [(0, 2, 3), (2, 4, 2), (3, 0, 1), (3, 2, 4)]

theorem o20d_perm : permB 100 7 o20d_X = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
/-- `|C_P(x)| ≤ 10` -/
theorem cent_o20d : Nat.card (Subgroup.centralizer {permOfArr 100 (unpack 100 7 o20d_X)} ⊓ hs100P :
    Subgroup (Equiv.Perm (Fin 100))) ≤ 10 :=
  card_cent_hs100P_K o20d_perm (rels := o20d_rels) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

end CFSG.LeanEval.Ore.P5A
