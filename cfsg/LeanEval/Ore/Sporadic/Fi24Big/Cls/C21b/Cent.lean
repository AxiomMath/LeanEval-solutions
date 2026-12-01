module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21b.Final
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

/-- **Centraliser bound** for the representative with letter word `C21b_rw`. -/
@[expose] def C21b_rw : List ℕ := [15, 0, 12, 13, 19, 24, 24, 0]
@[expose] def C21b_cw : List ℕ := [10, 15, 9, 20, 2, 20, 9, 5, 11, 7, 12, 10, 16, 10, 9, 18, 15, 21, 15, 19, 14, 16, 18, 23]

theorem C21b_valid : (Fi24Tables.pathR fi24_checks).Valid C21b_cs := valid_of_chk (by decide +kernel)

theorem C21b_hb : ∀ j < 6, (Fi24Tables.pathR fi24_checks).ev C21b_cs j =
    piF (evS (C21b_cw ++ C21b_rw ++ invW C21b_cw).reverse cb[j]!) := by
  intro j hj; interval_cases j <;> decide +kernel

theorem C21b_hfrc : ∀ i < 6, ∀ e j, C21b_frc i = some (e, j) → j < i ∧
    (fun z => (Fi24Tables.pathR fi24_checks).ev C21b_cs z)^[e] j = i := by
  intro i hi e j h
  interval_cases i
  all_goals first
    | (simp [C21b_frc, Prod.ext_iff] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨by norm_num, by decide +kernel⟩)
    | (exfalso; simp [C21b_frc] at h; done)

theorem C21b_cent : Nat.card (Subgroup.centralizer ({wordElt C21b_rw} : Set J)) ≤ 63 :=
  le_trans (cent_plain C21b_rw C21b_cw (by decide) (by decide) C21b_valid C21b_hb 21 1 C21b_frc C21b_A
    C21b_hfrc C21b_hA) (by decide)

end CFSG.LeanEval.Ore.Fi24S
