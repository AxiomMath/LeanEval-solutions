module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.Final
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

/-- **Centraliser bound** for the representative with letter word `C24d_rw`. -/
@[expose] def C24d_rw : List ℕ := [1, 9, 24, 21]
@[expose] def C24d_cw : List ℕ := [0, 19, 2, 0, 17, 6, 8, 17, 6, 11, 11, 16, 10, 8, 15, 15, 20, 17, 14, 14, 21, 25]

theorem C24d_valid : (Fi24Tables.pathR fi24_checks).Valid C24d_cs := valid_of_chk (by decide +kernel)

theorem C24d_hb : ∀ j < 6, (Fi24Tables.pathR fi24_checks).ev C24d_cs j =
    piF (evS (C24d_cw ++ C24d_rw ++ invW C24d_cw).reverse cb[j]!) := by
  intro j hj; interval_cases j <;> decide +kernel

theorem C24d_hfrc : ∀ i < 6, ∀ e j, C24d_frc i = some (e, j) → j < i ∧
    (fun z => (Fi24Tables.pathR fi24_checks).ev C24d_cs z)^[e] j = i := by
  intro i hi e j h
  interval_cases i
  all_goals first
    | (simp [C24d_frc, Prod.ext_iff] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨by norm_num, by decide +kernel⟩)
    | (exfalso; simp [C24d_frc] at h; done)

theorem C24d_cent : Nat.card (Subgroup.centralizer ({wordElt C24d_rw} : Set J)) ≤ 72 :=
  le_trans (cent_plain C24d_rw C24d_cw (by decide) (by decide) C24d_valid C24d_hb 24 1 C24d_frc C24d_A
    C24d_hfrc C24d_hA) (by decide)

end CFSG.LeanEval.Ore.Fi24S
