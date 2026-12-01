module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42b.Final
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

/-- **Centraliser bound** for the representative with letter word `C42b_rw`. -/
@[expose] def C42b_rw : List ℕ := [5, 2, 25, 17, 25, 8, 1, 21]
@[expose] def C42b_cw : List ℕ := [11, 15, 6, 14, 3, 4, 6, 11, 13, 13, 4, 8, 20, 23, 21, 10, 9, 15, 21, 13, 22, 14, 23, 17, 19, 25]

theorem C42b_valid : (Fi24Tables.pathR fi24_checks).Valid C42b_cs := valid_of_chk (by decide +kernel)

theorem C42b_hb : ∀ j < 6, (Fi24Tables.pathR fi24_checks).ev C42b_cs j =
    piF (evS (C42b_cw ++ C42b_rw ++ invW C42b_cw).reverse cb[j]!) := by
  intro j hj; interval_cases j <;> decide +kernel

theorem C42b_hfrc : ∀ i < 6, ∀ e j, C42b_frc i = some (e, j) → j < i ∧
    (fun z => (Fi24Tables.pathR fi24_checks).ev C42b_cs z)^[e] j = i := by
  intro i hi e j h
  interval_cases i
  all_goals first
    | (simp [C42b_frc, Prod.ext_iff] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨by norm_num, by decide +kernel⟩)
    | (exfalso; simp [C42b_frc] at h; done)

theorem C42b_cent : Nat.card (Subgroup.centralizer ({wordElt C42b_rw} : Set J)) ≤ 42 :=
  le_trans (cent_plain C42b_rw C42b_cw (by decide) (by decide) C42b_valid C42b_hb 42 1 C42b_frc C42b_A
    C42b_hfrc C42b_hA) (by decide)

end CFSG.LeanEval.Ore.Fi24S
