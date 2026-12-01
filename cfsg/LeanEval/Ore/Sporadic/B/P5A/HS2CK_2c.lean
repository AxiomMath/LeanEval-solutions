module

public import LeanEval.Ore.Sporadic.B.P5A.HS2CntKHS

public section

namespace CFSG.LeanEval.Ore.P5A

open CertificateChecks.KernelHS100 CFSG.KC.Enum CFSG.KS CFSG.KS.Raw CFSG.KC.Misc.ArrEnum
  CFSG.KC.Misc.ChainTail CFSG.RankThree.Native CFSG.Monster.B.Co2.Native CFSG.Monster.B.Co2
  CFSG.Monster.B.Mathieu CFSG.Certificates.Native

/-- packed representative of the outer class `2c` (order 2, `|C_HS:2|` = 80640) -/
@[expose] def o2c_X : ℕ := 2021756400204299809053413813009250425858662695476208321250260906877095351893817963123721584783552809635801482620003008860242015768686199382483801348730736809190892178171672844101151108148613335463327815157432576

@[expose] def o2c_rels : List (ℕ × ℕ × ℕ) := [(0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 0, 4), (1, 1, 2), (1, 1, 4), (1, 2, 1), (1, 2, 3), (2, 1, 1), (2, 1, 3), (2, 2, 2), (2, 2, 4), (3, 3, 2), (3, 3, 4), (4, 4, 1), (4, 4, 2), (4, 4, 3), (4, 4, 4)]

theorem o2c_perm : permB 100 7 o2c_X = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
/-- `|C_P(x)| ≤ 40320` -/
theorem cent_o2c : Nat.card (Subgroup.centralizer {permOfArr 100 (unpack 100 7 o2c_X)} ⊓ hs100P :
    Subgroup (Equiv.Perm (Fin 100))) ≤ 40320 :=
  card_cent_hs100P_K o2c_perm (rels := o2c_rels) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

end CFSG.LeanEval.Ore.P5A
