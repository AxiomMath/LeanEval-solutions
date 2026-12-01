module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.Final
public import LeanEval.Ore.Sporadic.Fi24Big.ClsFinal

public section

namespace CFSG.LeanEval.Ore.Fi24S

open Equiv CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.Fi24 CFSG.Sporadic.Th CFSG.Sporadic.Th.Native CFSG.Perm CFSG.Perm.Native CFSG.Sporadic.Fi24.Native CFSG.HardMathSupport.Timmesfeld.SporadicBalance CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Sylow CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three _root_.Timmesfeld.Fi24Cl CFSG.KC.Fi24FixP CFSG.KD.Fi24Base CFSG.KC.Fi24NetPt

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 4000000

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

/-- **Centraliser bound** for the representative with letter word `C39c_rw`. -/
@[expose] def C39c_rw : List ℕ := [0, 12, 25, 23, 16, 25, 4, 16]
@[expose] def C39c_cw : List ℕ := [17, 19, 3, 15, 3, 4, 16, 12, 15, 24, 7, 13, 15, 13, 9, 9, 13, 16, 19, 23, 15, 15, 18, 25, 22, 20]

theorem C39c_valid : (Fi24Tables.pathR fi24_checks).Valid C39c_cs := valid_of_chk (by decide +kernel)

theorem C39c_hb : ∀ j < 6, (Fi24Tables.pathR fi24_checks).ev C39c_cs j =
    piF (evS (C39c_cw ++ C39c_rw ++ invW C39c_cw).reverse cb[j]!) := by
  intro j hj; interval_cases j <;> decide +kernel

theorem C39c_hfrc : ∀ i < 6, ∀ e j, C39c_frc i = some (e, j) → j < i ∧
    (fun z => (Fi24Tables.pathR fi24_checks).ev C39c_cs z)^[e] j = i := by
  intro i hi e j h
  interval_cases i
  all_goals first
    | (simp [C39c_frc, Prod.ext_iff] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨by norm_num, by decide +kernel⟩)
    | (exfalso; simp [C39c_frc] at h; done)

theorem C39c_cent : Nat.card (Subgroup.centralizer ({wordElt C39c_rw} : Set J)) ≤ 117 :=
  le_trans (cent_plain C39c_rw C39c_cw (by decide) (by decide) C39c_valid C39c_hb 39 1 C39c_frc C39c_A
    C39c_hfrc C39c_hA) (by decide)

end CFSG.LeanEval.Ore.Fi24S
