module

public import LeanEval.Ore.Sporadic.B.P5A.HS2CntKHS

public section

namespace CFSG.LeanEval.Ore.P5A

open CertificateChecks.KernelHS100 CFSG.KC.Enum CFSG.KS CFSG.KS.Raw CFSG.KC.Misc.ArrEnum
  CFSG.KC.Misc.ChainTail CFSG.RankThree.Native CFSG.Monster.B.Co2.Native CFSG.Monster.B.Co2
  CFSG.Monster.B.Mathieu CFSG.Certificates.Native

/-- packed representative of the outer class `6d` (order 6, `|C_HS:2|` = 72) -/
@[expose] def o6d_X : ℕ := 1098073742342791447392314779974071597777968535267084357481023761276381246289347410729125106166613573814486645275185364771977285592307868215655472654459478398177292951601118858985557861727215531958299935769657403

@[expose] def o6d_rels : List (ℕ × ℕ × ℕ) := [(0, 4, 2), (1, 0, 1), (1, 4, 3), (2, 2, 1), (2, 2, 2), (2, 2, 3), (2, 2, 4), (4, 0, 4), (4, 1, 3)]

theorem o6d_perm : permB 100 7 o6d_X = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
/-- `|C_P(x)| ≤ 36` -/
theorem cent_o6d : Nat.card (Subgroup.centralizer {permOfArr 100 (unpack 100 7 o6d_X)} ⊓ hs100P :
    Subgroup (Equiv.Perm (Fin 100))) ≤ 36 :=
  card_cent_hs100P_K o6d_perm (rels := o6d_rels) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

end CFSG.LeanEval.Ore.P5A
