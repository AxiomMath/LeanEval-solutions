module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C20b.Final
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

/-- **Centraliser bound** for the representative with letter word `C20b_rw`. -/
@[expose] def C20b_rw : List ℕ := [2, 23, 2, 0, 20, 0, 9, 24]
@[expose] def C20b_cw : List ℕ := [4, 8, 16, 9, 2, 6, 11, 25, 9, 6, 14, 20, 18, 10, 16, 18, 13, 22, 18, 25]

theorem C20b_valid : (Fi24Tables.pathR fi24_checks).Valid C20b_cs := valid_of_chk (by decide +kernel)

theorem C20b_hb : ∀ j < 6, (Fi24Tables.pathR fi24_checks).ev C20b_cs j =
    piF (evS (C20b_cw ++ C20b_rw ++ invW C20b_cw).reverse cb[j]!) := by
  intro j hj; interval_cases j <;> decide +kernel

theorem C20b_hfrc : ∀ i < 6, ∀ e j, C20b_frc i = some (e, j) → j < i ∧
    (fun z => (Fi24Tables.pathR fi24_checks).ev C20b_cs z)^[e] j = i := by
  intro i hi e j h
  interval_cases i
  all_goals first
    | (simp [C20b_frc, Prod.ext_iff] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨by norm_num, by decide +kernel⟩)
    | (exfalso; simp [C20b_frc] at h; done)

theorem C20b_cent : Nat.card (Subgroup.centralizer ({wordElt C20b_rw} : Set J)) ≤ 80 :=
  le_trans (cent_plain C20b_rw C20b_cw (by decide) (by decide) C20b_valid C20b_hb 20 1 C20b_frc C20b_A
    C20b_hfrc C20b_hA) (by decide)

end CFSG.LeanEval.Ore.Fi24S
