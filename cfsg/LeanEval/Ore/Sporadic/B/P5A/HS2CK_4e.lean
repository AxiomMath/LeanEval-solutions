module

public import LeanEval.Ore.Sporadic.B.P5A.HS2CntKHS

public section

namespace CFSG.LeanEval.Ore.P5A

open CertificateChecks.KernelHS100 CFSG.KC.Enum CFSG.KS CFSG.KS.Raw CFSG.KC.Misc.ArrEnum
  CFSG.KC.Misc.ChainTail CFSG.RankThree.Native CFSG.Monster.B.Co2.Native CFSG.Monster.B.Co2
  CFSG.Monster.B.Mathieu CFSG.Certificates.Native

/-- packed representative of the outer class `4e` (order 4, `|C_HS:2|` = 192) -/
@[expose] def o4e_X : ℕ := 417110960739388787743850857858618757834400121256755671914104475623363184803946767594363059742915257766853763876738976862943979909113964273245609724576003056159555183934315528994272742843607406714167516852551902

@[expose] def o4e_rels : List (ℕ × ℕ × ℕ) := [(0, 0, 4), (0, 2, 2), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 1, 4), (2, 0, 2), (2, 2, 4), (3, 3, 4), (4, 4, 2), (4, 4, 4)]

theorem o4e_perm : permB 100 7 o4e_X = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
/-- `|C_P(x)| ≤ 96` -/
theorem cent_o4e : Nat.card (Subgroup.centralizer {permOfArr 100 (unpack 100 7 o4e_X)} ⊓ hs100P :
    Subgroup (Equiv.Perm (Fin 100))) ≤ 96 :=
  card_cent_hs100P_K o4e_perm (rels := o4e_rels) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

end CFSG.LeanEval.Ore.P5A
