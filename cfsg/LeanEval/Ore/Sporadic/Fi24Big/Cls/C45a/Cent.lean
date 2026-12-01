module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C45a.Final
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

/-- **Centraliser bound** for the representative with letter word `C45a_rw`. -/
@[expose] def C45a_rw : List ℕ := [24, 14, 9, 0, 13, 17, 20, 3]
@[expose] def C45a_cw : List ℕ := [15, 10, 5, 20, 2, 11, 24, 10, 25, 4, 10, 14, 23, 17, 8, 12, 12, 17, 15, 23, 13, 16, 18, 25, 20, 25]

theorem C45a_valid : (Fi24Tables.pathR fi24_checks).Valid C45a_cs := valid_of_chk (by decide +kernel)

theorem C45a_hb : ∀ j < 6, (Fi24Tables.pathR fi24_checks).ev C45a_cs j =
    piF (evS (C45a_cw ++ C45a_rw ++ invW C45a_cw).reverse cb[j]!) := by
  intro j hj; interval_cases j <;> decide +kernel

theorem C45a_hfrc : ∀ i < 6, ∀ e j, C45a_frc i = some (e, j) → j < i ∧
    (fun z => (Fi24Tables.pathR fi24_checks).ev C45a_cs z)^[e] j = i := by
  intro i hi e j h
  interval_cases i
  all_goals first
    | (simp [C45a_frc, Prod.ext_iff] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨by norm_num, by decide +kernel⟩)
    | (exfalso; simp [C45a_frc] at h; done)

theorem C45a_cent : Nat.card (Subgroup.centralizer ({wordElt C45a_rw} : Set J)) ≤ 45 :=
  le_trans (cent_plain C45a_rw C45a_cw (by decide) (by decide) C45a_valid C45a_hb 45 1 C45a_frc C45a_A
    C45a_hfrc C45a_hA) (by decide)

end CFSG.LeanEval.Ore.Fi24S
