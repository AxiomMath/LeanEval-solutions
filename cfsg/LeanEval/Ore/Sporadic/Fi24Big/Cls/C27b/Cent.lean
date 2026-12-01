module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27b.Final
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

/-- **Centraliser bound** for the representative with letter word `C27b_rw`. -/
@[expose] def C27b_rw : List ℕ := [4, 14, 8, 15, 5, 14, 16, 1]
@[expose] def C27b_cw : List ℕ := [11, 2, 12, 25, 0, 5, 23, 4, 13, 5, 9, 12, 24, 14, 11, 12, 21, 18, 15, 16, 14, 14, 24, 18, 24]

theorem C27b_valid : (Fi24Tables.pathR fi24_checks).Valid C27b_cs := valid_of_chk (by decide +kernel)

theorem C27b_hb : ∀ j < 6, (Fi24Tables.pathR fi24_checks).ev C27b_cs j =
    piF (evS (C27b_cw ++ C27b_rw ++ invW C27b_cw).reverse cb[j]!) := by
  intro j hj; interval_cases j <;> decide +kernel

theorem C27b_hfrc : ∀ i < 6, ∀ e j, C27b_frc i = some (e, j) → j < i ∧
    (fun z => (Fi24Tables.pathR fi24_checks).ev C27b_cs z)^[e] j = i := by
  intro i hi e j h
  interval_cases i
  all_goals first
    | (simp [C27b_frc, Prod.ext_iff] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨by norm_num, by decide +kernel⟩)
    | (exfalso; simp [C27b_frc] at h; done)

theorem C27b_cent : Nat.card (Subgroup.centralizer ({wordElt C27b_rw} : Set J)) ≤ 81 :=
  le_trans (cent_plain C27b_rw C27b_cw (by decide) (by decide) C27b_valid C27b_hb 27 1 C27b_frc C27b_A
    C27b_hfrc C27b_hA) (by decide)

end CFSG.LeanEval.Ore.Fi24S
