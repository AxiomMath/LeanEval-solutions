module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24g.Final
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

/-- **Centraliser bound** for the representative with letter word `C24g_rw`. -/
@[expose] def C24g_rw : List ℕ := [7, 8, 3, 25, 19, 5, 11, 9, 7, 8, 3, 25, 19, 5, 11, 9, 7, 8, 3, 25, 19, 5, 11, 9, 7, 8, 3, 25, 19, 5, 11, 9, 7, 8, 3, 25, 19, 5, 11, 9]
@[expose] def C24g_cw : List ℕ := [2, 14, 17, 8, 16, 3, 6, 20, 13, 21, 5, 8, 12, 23, 14, 8, 10, 13, 19, 15, 18, 23, 14, 14, 22, 17, 20, 24]

theorem C24g_valid : (Fi24Tables.pathR fi24_checks).Valid C24g_cs := valid_of_chk (by decide +kernel)

theorem C24g_hb : ∀ j < 6, (Fi24Tables.pathR fi24_checks).ev C24g_cs j =
    piF (evS (C24g_cw ++ C24g_rw ++ invW C24g_cw).reverse cb[j]!) := by
  intro j hj; interval_cases j <;> decide +kernel

theorem C24g_hfrc : ∀ i < 6, ∀ e j, C24g_frc i = some (e, j) → j < i ∧
    (fun z => (Fi24Tables.pathR fi24_checks).ev C24g_cs z)^[e] j = i := by
  intro i hi e j h
  interval_cases i
  all_goals first
    | (simp [C24g_frc, Prod.ext_iff] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨by norm_num, by decide +kernel⟩)
    | (exfalso; simp [C24g_frc] at h; done)

theorem C24g_cent : Nat.card (Subgroup.centralizer ({wordElt C24g_rw} : Set J)) ≤ 48 :=
  le_trans (cent_plain C24g_rw C24g_cw (by decide) (by decide) C24g_valid C24g_hb 24 1 C24g_frc C24g_A
    C24g_hfrc C24g_hA) (by decide)

end CFSG.LeanEval.Ore.Fi24S
