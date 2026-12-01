module

public import LeanEval.Ore.Sporadic.B.P5A.HS2CntKHS

public section

namespace CFSG.LeanEval.Ore.P5A

open CertificateChecks.KernelHS100 CFSG.KC.Enum CFSG.KS CFSG.KS.Raw CFSG.KC.Misc.ArrEnum
  CFSG.KC.Misc.ChainTail CFSG.RankThree.Native CFSG.Monster.B.Co2.Native CFSG.Monster.B.Co2
  CFSG.Monster.B.Mathieu CFSG.Certificates.Native

/-- packed representative of the outer class `6c` (order 6, `|C_HS:2|` = 720) -/
@[expose] def o6c_X : ℕ := 1005933886063639063491336174568698029651275539897191785448170851843541721289342021139404203881882216408454298472896408714889792227417677154479902650494809451049217217281914063577283055397638673972190647574979787

@[expose] def o6c_rels : List (ℕ × ℕ × ℕ) := [(0, 0, 2), (0, 0, 4), (1, 1, 3), (2, 2, 3), (2, 3, 2), (3, 2, 1), (3, 2, 4), (3, 3, 3)]

theorem o6c_perm : permB 100 7 o6c_X = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
/-- `|C_P(x)| ≤ 360` -/
theorem cent_o6c : Nat.card (Subgroup.centralizer {permOfArr 100 (unpack 100 7 o6c_X)} ⊓ hs100P :
    Subgroup (Equiv.Perm (Fin 100))) ≤ 360 :=
  card_cent_hs100P_K o6c_perm (rels := o6c_rels) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

end CFSG.LeanEval.Ore.P5A
