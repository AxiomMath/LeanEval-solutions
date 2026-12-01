module

public import LeanEval.Ore.Sporadic.B.P5A.HS2CntKHS

public section

namespace CFSG.LeanEval.Ore.P5A

open CertificateChecks.KernelHS100 CFSG.KC.Enum CFSG.KS CFSG.KS.Raw CFSG.KC.Misc.ArrEnum
  CFSG.KC.Misc.ChainTail CFSG.RankThree.Native CFSG.Monster.B.Co2.Native CFSG.Monster.B.Co2
  CFSG.Monster.B.Mathieu CFSG.Certificates.Native

/-- packed representative of the outer class `20c` (order 20, `|C_HS:2|` = 20) -/
@[expose] def o20c_X : ℕ := 2638443772336957217928083372844568558941957327704235584154401576943204749911128772782393419937176490236594897569245676791736648619156932599460009585417378720159193413443407034160350103624862990845357452033021638

@[expose] def o20c_rels : List (ℕ × ℕ × ℕ) := [(0, 2, 4), (2, 1, 1)]

theorem o20c_perm : permB 100 7 o20c_X = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
/-- `|C_P(x)| ≤ 10` -/
theorem cent_o20c : Nat.card (Subgroup.centralizer {permOfArr 100 (unpack 100 7 o20c_X)} ⊓ hs100P :
    Subgroup (Equiv.Perm (Fin 100))) ≤ 10 :=
  card_cent_hs100P_K o20c_perm (rels := o20c_rels) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

end CFSG.LeanEval.Ore.P5A
