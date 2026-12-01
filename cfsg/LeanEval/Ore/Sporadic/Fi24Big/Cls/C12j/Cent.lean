module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.Final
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

/-- **Centraliser bound** for the representative with letter word `C12j_rw`. -/
@[expose] def C12j_rw : List ℕ := [23, 1, 16, 2, 25, 8, 20, 3, 23, 1, 16, 2, 25, 8, 20, 3]
@[expose] def C12j_cw : List ℕ := [2, 20, 8, 20, 3, 5, 18, 10, 21, 6, 9, 10, 13, 19, 24, 10, 14, 21, 18, 14, 19, 15, 22, 24]

theorem C12j_valid : (Fi24Tables.pathR fi24_checks).Valid C12j_cs := valid_of_chk (by decide +kernel)

theorem C12j_hb : ∀ j < 6, (Fi24Tables.pathR fi24_checks).ev C12j_cs j =
    piF (evS (C12j_cw ++ C12j_rw ++ invW C12j_cw).reverse cb[j]!) := by
  intro j hj; interval_cases j <;> decide +kernel

theorem C12j_hfrc : ∀ i < 6, ∀ e j, C12j_frc i = some (e, j) → j < i ∧
    (fun z => (Fi24Tables.pathR fi24_checks).ev C12j_cs z)^[e] j = i := by
  intro i hi e j h
  interval_cases i
  all_goals first
    | (simp [C12j_frc, Prod.ext_iff] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨by norm_num, by decide +kernel⟩)
    | (exfalso; simp [C12j_frc] at h; done)

theorem C12j_cent : Nat.card (Subgroup.centralizer ({wordElt C12j_rw} : Set J)) ≤ 864 :=
  le_trans (cent_plain C12j_rw C12j_cw (by decide) (by decide) C12j_valid C12j_hb 12 1 C12j_frc C12j_A
    C12j_hfrc C12j_hA) (by decide)

end CFSG.LeanEval.Ore.Fi24S
