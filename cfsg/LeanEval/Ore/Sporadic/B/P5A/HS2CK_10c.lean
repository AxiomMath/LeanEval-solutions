module

public import LeanEval.Ore.Sporadic.B.P5A.HS2CntKHS

public section

namespace CFSG.LeanEval.Ore.P5A

open CertificateChecks.KernelHS100 CFSG.KC.Enum CFSG.KS CFSG.KS.Raw CFSG.KC.Misc.ArrEnum
  CFSG.KC.Misc.ChainTail CFSG.RankThree.Native CFSG.Monster.B.Co2.Native CFSG.Monster.B.Co2
  CFSG.Monster.B.Mathieu CFSG.Certificates.Native

/-- packed representative of the outer class `10c` (order 10, `|C_HS:2|` = 60) -/
@[expose] def o10c_X : ℕ := 4035512352615181511542644399487171332643874481775172289678729972922045469467030835662963951010433749821771545211216926572380275607648718281849974629839765298817039675480770189502165677138784333476938351865028230

@[expose] def o10c_rels : List (ℕ × ℕ × ℕ) := [(1, 0, 2), (2, 3, 1)]

theorem o10c_perm : permB 100 7 o10c_X = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
/-- `|C_P(x)| ≤ 30` -/
theorem cent_o10c : Nat.card (Subgroup.centralizer {permOfArr 100 (unpack 100 7 o10c_X)} ⊓ hs100P :
    Subgroup (Equiv.Perm (Fin 100))) ≤ 30 :=
  card_cent_hs100P_K o10c_perm (rels := o10c_rels) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

end CFSG.LeanEval.Ore.P5A
