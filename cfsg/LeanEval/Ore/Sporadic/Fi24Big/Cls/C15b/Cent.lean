module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.Final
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

/-- **Centraliser bound** for the representative with letter word `C15b_rw`. -/
@[expose] def C15b_rw : List ℕ := [8, 13, 3, 22, 3, 6, 22, 12, 6]
@[expose] def C15b_cw : List ℕ := [9, 7, 8, 5, 0, 11, 17, 18, 14, 4, 17, 11, 8, 25, 8, 17, 25, 16, 15, 15, 13, 17, 25, 19]

theorem C15b_valid : (Fi24Tables.pathR fi24_checks).Valid C15b_cs := valid_of_chk (by decide +kernel)

theorem C15b_hb : ∀ j < 6, (Fi24Tables.pathR fi24_checks).ev C15b_cs j =
    piF (evS (C15b_cw ++ C15b_rw ++ invW C15b_cw).reverse cb[j]!) := by
  intro j hj; interval_cases j <;> decide +kernel

theorem C15b_hfrc : ∀ i < 6, ∀ e j, C15b_frc i = some (e, j) → j < i ∧
    (fun z => (Fi24Tables.pathR fi24_checks).ev C15b_cs z)^[e] j = i := by
  intro i hi e j h
  interval_cases i
  all_goals first
    | (simp [C15b_frc, Prod.ext_iff] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨by norm_num, by decide +kernel⟩)
    | (exfalso; simp [C15b_frc] at h; done)

theorem C15b_cent : Nat.card (Subgroup.centralizer ({wordElt C15b_rw} : Set J)) ≤ 405 :=
  le_trans (cent_plain C15b_rw C15b_cw (by decide) (by decide) C15b_valid C15b_hb 15 1 C15b_frc C15b_A
    C15b_hfrc C15b_hA) (by decide)

end CFSG.LeanEval.Ore.Fi24S
