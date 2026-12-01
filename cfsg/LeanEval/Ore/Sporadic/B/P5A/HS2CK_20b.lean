module

public import LeanEval.Ore.Sporadic.B.P5A.HS2CntKHS

public section

namespace CFSG.LeanEval.Ore.P5A

open CertificateChecks.KernelHS100 CFSG.KC.Enum CFSG.KS CFSG.KS.Raw CFSG.KC.Misc.ArrEnum
  CFSG.KC.Misc.ChainTail CFSG.RankThree.Native CFSG.Monster.B.Co2.Native CFSG.Monster.B.Co2
  CFSG.Monster.B.Mathieu CFSG.Certificates.Native

/-- packed representative of the outer class `20b` (order 20, `|C_HS:2|` = 20) -/
@[expose] def o20b_X : ℕ := 2270574981155737836984208039243513065460514958031557669784361853686340585269142629016532870501714185107905769859629040007624976370485416545579157630247982836622552033380504549496419421540187308817985266546534846

@[expose] def o20b_rels : List (ℕ × ℕ × ℕ) := [(0, 1, 4), (1, 2, 3)]

theorem o20b_perm : permB 100 7 o20b_X = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
/-- `|C_P(x)| ≤ 10` -/
theorem cent_o20b : Nat.card (Subgroup.centralizer {permOfArr 100 (unpack 100 7 o20b_X)} ⊓ hs100P :
    Subgroup (Equiv.Perm (Fin 100))) ≤ 10 :=
  card_cent_hs100P_K o20b_perm (rels := o20b_rels) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

end CFSG.LeanEval.Ore.P5A
