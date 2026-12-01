module

public import LeanEval.Ore.Sporadic.B.P5A.HS2CntKHS

public section

namespace CFSG.LeanEval.Ore.P5A

open CertificateChecks.KernelHS100 CFSG.KC.Enum CFSG.KS CFSG.KS.Raw CFSG.KC.Misc.ArrEnum
  CFSG.KC.Misc.ChainTail CFSG.RankThree.Native CFSG.Monster.B.Co2.Native CFSG.Monster.B.Co2
  CFSG.Monster.B.Mathieu CFSG.Certificates.Native

/-- packed representative of the outer class `30a` (order 30, `|C_HS:2|` = 30) -/
@[expose] def o30a_X : ℕ := 3348086076479237275024004350128732492083432706665201675463427457748445735359800150091286789915530143203325815949718094548302750323114608087344597617666636605288570891967612522463486528970422521427308090372135373

@[expose] def o30a_rels : List (ℕ × ℕ × ℕ) := [(0, 1, 3), (1, 2, 2)]

theorem o30a_perm : permB 100 7 o30a_X = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
/-- `|C_P(x)| ≤ 15` -/
theorem cent_o30a : Nat.card (Subgroup.centralizer {permOfArr 100 (unpack 100 7 o30a_X)} ⊓ hs100P :
    Subgroup (Equiv.Perm (Fin 100))) ≤ 15 :=
  card_cent_hs100P_K o30a_perm (rels := o30a_rels) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

end CFSG.LeanEval.Ore.P5A
