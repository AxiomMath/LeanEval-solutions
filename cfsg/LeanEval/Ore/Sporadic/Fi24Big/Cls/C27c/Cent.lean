module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.Final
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

/-- **Centraliser bound** for the representative with letter word `C27c_rw`. -/
@[expose] def C27c_rw : List ℕ := [1, 1, 20, 2, 16, 15, 16, 11]
@[expose] def C27c_cw : List ℕ := [23, 14, 6, 20, 3, 4, 21, 15, 19, 4, 8, 11, 18, 25, 9, 12, 12, 22, 19, 14, 13, 23, 24]

theorem C27c_valid : (Fi24Tables.pathR fi24_checks).Valid C27c_cs := valid_of_chk (by decide +kernel)

theorem C27c_hb : ∀ j < 6, (Fi24Tables.pathR fi24_checks).ev C27c_cs j =
    piF (evS (C27c_cw ++ C27c_rw ++ invW C27c_cw).reverse cb[j]!) := by
  intro j hj; interval_cases j <;> decide +kernel

theorem C27c_hfrc : ∀ i < 6, ∀ e j, C27c_frc i = some (e, j) → j < i ∧
    (fun z => (Fi24Tables.pathR fi24_checks).ev C27c_cs z)^[e] j = i := by
  intro i hi e j h
  interval_cases i
  all_goals first
    | (simp [C27c_frc, Prod.ext_iff] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨by norm_num, by decide +kernel⟩)
    | (exfalso; simp [C27c_frc] at h; done)

theorem C27c_cent : Nat.card (Subgroup.centralizer ({wordElt C27c_rw} : Set J)) ≤ 81 :=
  le_trans (cent_plain C27c_rw C27c_cw (by decide) (by decide) C27c_valid C27c_hb 27 1 C27c_frc C27c_A
    C27c_hfrc C27c_hA) (by decide)

end CFSG.LeanEval.Ore.Fi24S
