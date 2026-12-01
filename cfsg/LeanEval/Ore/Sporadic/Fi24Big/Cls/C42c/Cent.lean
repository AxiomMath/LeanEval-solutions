module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42c.Final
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

/-- **Centraliser bound** for the representative with letter word `C42c_rw`. -/
@[expose] def C42c_rw : List ℕ := [5, 2, 25, 17, 25, 8, 1, 21, 5, 2, 25, 17, 25, 8, 1, 21, 5, 2, 25, 17, 25, 8, 1, 21, 5, 2, 25, 17, 25, 8, 1, 21, 5, 2, 25, 17, 25, 8, 1, 21, 5, 2, 25, 17, 25, 8, 1, 21, 5, 2, 25, 17, 25, 8, 1, 21, 5, 2, 25, 17, 25, 8, 1, 21, 5, 2, 25, 17, 25, 8, 1, 21, 5, 2, 25, 17, 25, 8, 1, 21, 5, 2, 25, 17, 25, 8, 1, 21]
@[expose] def C42c_cw : List ℕ := [8, 14, 21, 17, 2, 6, 19, 4, 10, 4, 8, 11, 21, 16, 11, 8, 18, 12, 14, 19, 14, 13, 21, 16, 22, 24]

theorem C42c_valid : (Fi24Tables.pathR fi24_checks).Valid C42c_cs := valid_of_chk (by decide +kernel)

theorem C42c_hb : ∀ j < 6, (Fi24Tables.pathR fi24_checks).ev C42c_cs j =
    piF (evS (C42c_cw ++ C42c_rw ++ invW C42c_cw).reverse cb[j]!) := by
  intro j hj; interval_cases j <;> decide +kernel

theorem C42c_hfrc : ∀ i < 6, ∀ e j, C42c_frc i = some (e, j) → j < i ∧
    (fun z => (Fi24Tables.pathR fi24_checks).ev C42c_cs z)^[e] j = i := by
  intro i hi e j h
  interval_cases i
  all_goals first
    | (simp [C42c_frc, Prod.ext_iff] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨by norm_num, by decide +kernel⟩)
    | (exfalso; simp [C42c_frc] at h; done)

theorem C42c_cent : Nat.card (Subgroup.centralizer ({wordElt C42c_rw} : Set J)) ≤ 42 :=
  le_trans (cent_plain C42c_rw C42c_cw (by decide) (by decide) C42c_valid C42c_hb 42 1 C42c_frc C42c_A
    C42c_hfrc C42c_hA) (by decide)

end CFSG.LeanEval.Ore.Fi24S
