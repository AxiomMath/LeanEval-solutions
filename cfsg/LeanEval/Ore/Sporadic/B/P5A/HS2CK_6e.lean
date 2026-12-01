module

public import LeanEval.Ore.Sporadic.B.P5A.HS2CntKHS

public section

namespace CFSG.LeanEval.Ore.P5A

open CertificateChecks.KernelHS100 CFSG.KC.Enum CFSG.KS CFSG.KS.Raw CFSG.KC.Misc.ArrEnum
  CFSG.KC.Misc.ChainTail CFSG.RankThree.Native CFSG.Monster.B.Co2.Native CFSG.Monster.B.Co2
  CFSG.Monster.B.Mathieu CFSG.Certificates.Native

/-- packed representative of the outer class `6e` (order 6, `|C_HS:2|` = 48) -/
@[expose] def o6e_X : ℕ := 1003804647748022842584968178579022166913242435560660049171834566535433263546501303067105804124032676694074142181831274425861567004828486374975014221254130667961541141587317751105106528562856195814562201950552454

@[expose] def o6e_rels : List (ℕ × ℕ × ℕ) := [(0, 0, 2), (0, 0, 4), (1, 2, 4), (1, 3, 1), (2, 1, 2), (2, 3, 3), (3, 2, 3)]

theorem o6e_perm : permB 100 7 o6e_X = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
/-- `|C_P(x)| ≤ 24` -/
theorem cent_o6e : Nat.card (Subgroup.centralizer {permOfArr 100 (unpack 100 7 o6e_X)} ⊓ hs100P :
    Subgroup (Equiv.Perm (Fin 100))) ≤ 24 :=
  card_cent_hs100P_K o6e_perm (rels := o6e_rels) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

end CFSG.LeanEval.Ore.P5A
