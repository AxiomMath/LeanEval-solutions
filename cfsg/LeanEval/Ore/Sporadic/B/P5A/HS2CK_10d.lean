module

public import LeanEval.Ore.Sporadic.B.P5A.HS2CntKHS

public section

namespace CFSG.LeanEval.Ore.P5A

open CertificateChecks.KernelHS100 CFSG.KC.Enum CFSG.KS CFSG.KS.Raw CFSG.KC.Misc.ArrEnum
  CFSG.KC.Misc.ChainTail CFSG.RankThree.Native CFSG.Monster.B.Co2.Native CFSG.Monster.B.Co2
  CFSG.Monster.B.Mathieu CFSG.Certificates.Native

/-- packed representative of the outer class `10d` (order 10, `|C_HS:2|` = 10) -/
@[expose] def o10d_X : ℕ := 904813976312752387100121581385700472515576285880815882083297945481477072761377742360065760331204874300504755218943100857851113053510321928404130171043795850988510175471647660891195997822739227706008525915735362

@[expose] def o10d_rels : List (ℕ × ℕ × ℕ) := [(0, 2, 4), (1, 0, 2), (2, 1, 4)]

theorem o10d_perm : permB 100 7 o10d_X = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
/-- `|C_P(x)| ≤ 5` -/
theorem cent_o10d : Nat.card (Subgroup.centralizer {permOfArr 100 (unpack 100 7 o10d_X)} ⊓ hs100P :
    Subgroup (Equiv.Perm (Fin 100))) ≤ 5 :=
  card_cent_hs100P_K o10d_perm (rels := o10d_rels) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

end CFSG.LeanEval.Ore.P5A
