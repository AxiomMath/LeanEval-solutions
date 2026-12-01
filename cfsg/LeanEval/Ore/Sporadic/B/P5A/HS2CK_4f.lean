module

public import LeanEval.Ore.Sporadic.B.P5A.HS2CntKHS

public section

namespace CFSG.LeanEval.Ore.P5A

open CertificateChecks.KernelHS100 CFSG.KC.Enum CFSG.KS CFSG.KS.Raw CFSG.KC.Misc.ArrEnum
  CFSG.KC.Misc.ChainTail CFSG.RankThree.Native CFSG.Monster.B.Co2.Native CFSG.Monster.B.Co2
  CFSG.Monster.B.Mathieu CFSG.Certificates.Native

/-- packed representative of the outer class `4f` (order 4, `|C_HS:2|` = 80) -/
@[expose] def o4f_X : ℕ := 2641473583974251681559365658055370691566936847186650838481542310975768108777678978600614237431714275504748055317195953125338289820259887964504703799118731806105735132681811741507399237979509265289292085976940840

@[expose] def o4f_rels : List (ℕ × ℕ × ℕ) := [(0, 0, 4), (1, 1, 4), (1, 2, 1), (1, 3, 2), (2, 1, 3), (2, 2, 4), (2, 3, 1), (3, 1, 2), (3, 2, 3), (3, 3, 4), (4, 4, 4)]

theorem o4f_perm : permB 100 7 o4f_X = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
/-- `|C_P(x)| ≤ 40` -/
theorem cent_o4f : Nat.card (Subgroup.centralizer {permOfArr 100 (unpack 100 7 o4f_X)} ⊓ hs100P :
    Subgroup (Equiv.Perm (Fin 100))) ≤ 40 :=
  card_cent_hs100P_K o4f_perm (rels := o4f_rels) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

end CFSG.LeanEval.Ore.P5A
