module

public import LeanEval.Ore.Sporadic.HN5b.KpCard
public import LeanEval.Ore.Sporadic.HN5b.OConjW

/-! `|C_Kp(x)| ≤ 2000` for `x = kev xw`, transported from the C(2A) block. -/

public section

set_option maxRecDepth 1000000

namespace HN5b

open CFSG.Sporadic.HNSchreier CFSG.LeanEval.Ore.HNCls

theorem expandK_xw : expandK xw = CFSG.LeanEval.Ore.HNC2A.kExp CFSG.LeanEval.Ore.HNC2A.xkW := by
  decide +kernel

theorem eK_xw : eK (kev xw) = ⟨wordPH (CFSG.LeanEval.Ore.HNC2A.kExp CFSG.LeanEval.Ore.HNC2A.xkW),
    CFSG.LeanEval.Ore.HNC2A.kExp_mem _⟩ := by
  apply Subtype.ext
  show ((eK (kev xw) : CFSG.LeanEval.Ore.HNC2A.Kp) : PH) = wordPH (CFSG.LeanEval.Ore.HNC2A.kExp CFSG.LeanEval.Ore.HNC2A.xkW)
  rw [eK_coe, kev_coe (by decide), wordPH_ev (CFSG.LeanEval.Ore.HNC2A.kExp CFSG.LeanEval.Ore.HNC2A.xkW),
    ← expandK_xw]

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 4000000 in
theorem c2a_x : Nat.card (Subgroup.centralizer ({(⟨wordPH (CFSG.LeanEval.Ore.HNC2A.kExp CFSG.LeanEval.Ore.HNC2A.xkW),
      CFSG.LeanEval.Ore.HNC2A.kExp_mem _⟩ : CFSG.LeanEval.Ore.HNC2A.Kp)} : Set CFSG.LeanEval.Ore.HNC2A.Kp)) ≤ 2000 :=
  (CFSG.LeanEval.Ore.HNC2A.c2a_final h2a).2.2.2.2.2.2.2.1

theorem x_cent : Nat.card (Subgroup.centralizer ({kev xw} : Set Kp)) ≤ 2000 :=
  cent_le_of_equiv_sub eK eK_xw c2a_x

end HN5b
