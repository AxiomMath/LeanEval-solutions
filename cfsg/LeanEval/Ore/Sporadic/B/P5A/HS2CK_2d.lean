module

public import LeanEval.Ore.Sporadic.B.P5A.HS2CntKHS

public section

namespace CFSG.LeanEval.Ore.P5A

open CertificateChecks.KernelHS100 CFSG.KC.Enum CFSG.KS CFSG.KS.Raw CFSG.KC.Misc.ArrEnum
  CFSG.KC.Misc.ChainTail CFSG.RankThree.Native CFSG.Monster.B.Co2.Native CFSG.Monster.B.Co2
  CFSG.Monster.B.Mathieu CFSG.Certificates.Native

/-- packed representative of the outer class `2d` (order 2, `|C_HS:2|` = 3840) -/
@[expose] def o2d_X : ℕ := 1854224443587375289274209338802436947429948249916987798377614075277420894085787517272217179498201642972532915087973042143175644098673707774225273439807054488188765275010581480595172462257395843006121166600437888

@[expose] def o2d_rels : List (ℕ × ℕ × ℕ) := [(0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 0, 4), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 1, 4), (2, 2, 1), (2, 2, 2), (2, 2, 3), (2, 2, 4), (3, 3, 2), (3, 3, 4), (4, 4, 2), (4, 4, 4)]

theorem o2d_perm : permB 100 7 o2d_X = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
/-- `|C_P(x)| ≤ 1920` -/
theorem cent_o2d : Nat.card (Subgroup.centralizer {permOfArr 100 (unpack 100 7 o2d_X)} ⊓ hs100P :
    Subgroup (Equiv.Perm (Fin 100))) ≤ 1920 :=
  card_cent_hs100P_K o2d_perm (rels := o2d_rels) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

end CFSG.LeanEval.Ore.P5A
