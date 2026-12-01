module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C45b.Final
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

/-- **Centraliser bound** for the representative with letter word `C45b_rw`. -/
@[expose] def C45b_rw : List ℕ := [24, 14, 9, 0, 13, 17, 20, 3, 24, 14, 9, 0, 13, 17, 20, 3]
@[expose] def C45b_cw : List ℕ := [3, 6, 18, 12, 2, 25, 11, 13, 11, 7, 8, 15, 8, 16, 14, 11, 14, 19, 15, 24, 14, 12, 20, 16, 24]

theorem C45b_valid : (Fi24Tables.pathR fi24_checks).Valid C45b_cs := valid_of_chk (by decide +kernel)

theorem C45b_hb : ∀ j < 6, (Fi24Tables.pathR fi24_checks).ev C45b_cs j =
    piF (evS (C45b_cw ++ C45b_rw ++ invW C45b_cw).reverse cb[j]!) := by
  intro j hj; interval_cases j <;> decide +kernel

theorem C45b_hfrc : ∀ i < 6, ∀ e j, C45b_frc i = some (e, j) → j < i ∧
    (fun z => (Fi24Tables.pathR fi24_checks).ev C45b_cs z)^[e] j = i := by
  intro i hi e j h
  interval_cases i
  all_goals first
    | (simp [C45b_frc, Prod.ext_iff] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨by norm_num, by decide +kernel⟩)
    | (exfalso; simp [C45b_frc] at h; done)

theorem C45b_cent : Nat.card (Subgroup.centralizer ({wordElt C45b_rw} : Set J)) ≤ 45 :=
  le_trans (cent_plain C45b_rw C45b_cw (by decide) (by decide) C45b_valid C45b_hb 45 1 C45b_frc C45b_A
    C45b_hfrc C45b_hA) (by decide)

end CFSG.LeanEval.Ore.Fi24S
