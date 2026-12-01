module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.Final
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

/-- **Centraliser bound** for the representative with letter word `C39d_rw`. -/
@[expose] def C39d_rw : List ℕ := [0, 12, 25, 23, 16, 25, 4, 16, 0, 12, 25, 23, 16, 25, 4, 16]
@[expose] def C39d_cw : List ℕ := [0, 23, 2, 16, 6, 0, 4, 14, 19, 7, 7, 20, 9, 22, 10, 10, 14, 14, 24, 20, 12, 15, 15, 22, 24, 18]

theorem C39d_valid : (Fi24Tables.pathR fi24_checks).Valid C39d_cs := valid_of_chk (by decide +kernel)

theorem C39d_hb : ∀ j < 6, (Fi24Tables.pathR fi24_checks).ev C39d_cs j =
    piF (evS (C39d_cw ++ C39d_rw ++ invW C39d_cw).reverse cb[j]!) := by
  intro j hj; interval_cases j <;> decide +kernel

theorem C39d_hfrc : ∀ i < 6, ∀ e j, C39d_frc i = some (e, j) → j < i ∧
    (fun z => (Fi24Tables.pathR fi24_checks).ev C39d_cs z)^[e] j = i := by
  intro i hi e j h
  interval_cases i
  all_goals first
    | (simp [C39d_frc, Prod.ext_iff] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨by norm_num, by decide +kernel⟩)
    | (exfalso; simp [C39d_frc] at h; done)

theorem C39d_cent : Nat.card (Subgroup.centralizer ({wordElt C39d_rw} : Set J)) ≤ 117 :=
  le_trans (cent_plain C39d_rw C39d_cw (by decide) (by decide) C39d_valid C39d_hb 39 1 C39d_frc C39d_A
    C39d_hfrc C39d_hA) (by decide)

end CFSG.LeanEval.Ore.Fi24S
