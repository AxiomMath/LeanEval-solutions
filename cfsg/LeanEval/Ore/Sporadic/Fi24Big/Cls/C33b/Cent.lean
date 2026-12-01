module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33b.Final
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

/-- **Centraliser bound** for the representative with letter word `C33b_rw`. -/
@[expose] def C33b_rw : List ℕ := [18, 15, 16, 12, 18, 1, 15, 7, 18, 15, 16, 12, 18, 1, 15, 7, 18, 15, 16, 12, 18, 1, 15, 7, 18, 15, 16, 12, 18, 1, 15, 7, 18, 15, 16, 12, 18, 1, 15, 7]
@[expose] def C33b_cw : List ℕ := [10, 4, 22, 8, 0, 7, 12, 23, 6, 10, 22, 13, 18, 11, 12, 15, 17, 12, 14, 16, 14, 24, 19, 25]

theorem C33b_valid : (Fi24Tables.pathR fi24_checks).Valid C33b_cs := valid_of_chk (by decide +kernel)

theorem C33b_hb : ∀ j < 6, (Fi24Tables.pathR fi24_checks).ev C33b_cs j =
    piF (evS (C33b_cw ++ C33b_rw ++ invW C33b_cw).reverse cb[j]!) := by
  intro j hj; interval_cases j <;> decide +kernel

theorem C33b_hfrc : ∀ i < 6, ∀ e j, C33b_frc i = some (e, j) → j < i ∧
    (fun z => (Fi24Tables.pathR fi24_checks).ev C33b_cs z)^[e] j = i := by
  intro i hi e j h
  interval_cases i
  all_goals first
    | (simp [C33b_frc, Prod.ext_iff] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨by norm_num, by decide +kernel⟩)
    | (exfalso; simp [C33b_frc] at h; done)

theorem C33b_cent : Nat.card (Subgroup.centralizer ({wordElt C33b_rw} : Set J)) ≤ 33 :=
  le_trans (cent_plain C33b_rw C33b_cw (by decide) (by decide) C33b_valid C33b_hb 33 1 C33b_frc C33b_A
    C33b_hfrc C33b_hA) (by decide)

end CFSG.LeanEval.Ore.Fi24S
