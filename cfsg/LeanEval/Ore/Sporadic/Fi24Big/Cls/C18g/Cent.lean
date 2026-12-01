module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.Final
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

/-- **Centraliser bound** for the representative with letter word `C18g_rw`. -/
@[expose] def C18g_rw : List ℕ := [24, 14, 15, 20, 12, 25, 6, 3]
@[expose] def C18g_cw : List ℕ := [4, 2, 11, 20, 3, 10, 13, 21, 9, 5, 10, 13, 13, 17, 8, 11, 15, 18, 14, 13, 18, 15, 17, 19, 21, 25]

theorem C18g_valid : (Fi24Tables.pathR fi24_checks).Valid C18g_cs := valid_of_chk (by decide +kernel)

theorem C18g_hb : ∀ j < 6, (Fi24Tables.pathR fi24_checks).ev C18g_cs j =
    piF (evS (C18g_cw ++ C18g_rw ++ invW C18g_cw).reverse cb[j]!) := by
  intro j hj; interval_cases j <;> decide +kernel

theorem C18g_hfrc : ∀ i < 6, ∀ e j, C18g_frc i = some (e, j) → j < i ∧
    (fun z => (Fi24Tables.pathR fi24_checks).ev C18g_cs z)^[e] j = i := by
  intro i hi e j h
  interval_cases i
  all_goals first
    | (simp [C18g_frc, Prod.ext_iff] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨by norm_num, by decide +kernel⟩)
    | (exfalso; simp [C18g_frc] at h; done)

theorem C18g_cent : Nat.card (Subgroup.centralizer ({wordElt C18g_rw} : Set J)) ≤ 108 :=
  le_trans (cent_plain C18g_rw C18g_cw (by decide) (by decide) C18g_valid C18g_hb 18 1 C18g_frc C18g_A
    C18g_hfrc C18g_hA) (by decide)

end CFSG.LeanEval.Ore.Fi24S
