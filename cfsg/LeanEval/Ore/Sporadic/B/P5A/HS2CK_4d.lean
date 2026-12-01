module

public import LeanEval.Ore.Sporadic.B.P5A.HS2CntKHS

public section

namespace CFSG.LeanEval.Ore.P5A

open CertificateChecks.KernelHS100 CFSG.KC.Enum CFSG.KS CFSG.KS.Raw CFSG.KC.Misc.ArrEnum
  CFSG.KC.Misc.ChainTail CFSG.RankThree.Native CFSG.Monster.B.Co2.Native CFSG.Monster.B.Co2
  CFSG.Monster.B.Mathieu CFSG.Certificates.Native

/-- packed representative of the outer class `4d` (order 4, `|C_HS:2|` = 640) -/
@[expose] def o4d_X : ℕ := 2894004376573677711315884821035395416768444944205739897288645061081300500929561194538748552148018247312853618009335138076080263472650578304285555801564071729626950766170947423393841374633173821672902254038892899

@[expose] def o4d_rels : List (ℕ × ℕ × ℕ) := [(0, 0, 4), (1, 1, 2), (1, 1, 4), (1, 2, 1), (1, 2, 3), (2, 1, 1), (2, 1, 3), (2, 2, 2), (2, 2, 4), (3, 3, 4), (4, 4, 4)]

theorem o4d_perm : permB 100 7 o4d_X = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
/-- `|C_P(x)| ≤ 320` -/
theorem cent_o4d : Nat.card (Subgroup.centralizer {permOfArr 100 (unpack 100 7 o4d_X)} ⊓ hs100P :
    Subgroup (Equiv.Perm (Fin 100))) ≤ 320 :=
  card_cent_hs100P_K o4d_perm (rels := o4d_rels) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

end CFSG.LeanEval.Ore.P5A
