module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C14b.Final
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

/-- **Centraliser bound** for the representative with letter word `C14b_rw`. -/
@[expose] def C14b_rw : List ℕ := [0, 17, 17, 19, 25, 19, 10, 14]
@[expose] def C14b_cw : List ℕ := [8, 6, 9, 22, 3, 7, 7, 4, 15, 6, 24, 9, 21, 13, 11, 12, 12, 18, 14, 13, 21, 25, 19]

theorem C14b_valid : (Fi24Tables.pathR fi24_checks).Valid C14b_cs := valid_of_chk (by decide +kernel)

theorem C14b_hb : ∀ j < 6, (Fi24Tables.pathR fi24_checks).ev C14b_cs j =
    piF (evS (C14b_cw ++ C14b_rw ++ invW C14b_cw).reverse cb[j]!) := by
  intro j hj; interval_cases j <;> decide +kernel

theorem C14b_hfrc : ∀ i < 6, ∀ e j, C14b_frc i = some (e, j) → j < i ∧
    (fun z => (Fi24Tables.pathR fi24_checks).ev C14b_cs z)^[e] j = i := by
  intro i hi e j h
  interval_cases i
  all_goals first
    | (simp [C14b_frc, Prod.ext_iff] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨by norm_num, by decide +kernel⟩)
    | (exfalso; simp [C14b_frc] at h; done)

theorem C14b_cent : Nat.card (Subgroup.centralizer ({wordElt C14b_rw} : Set J)) ≤ 42 :=
  le_trans (cent_plain C14b_rw C14b_cw (by decide) (by decide) C14b_valid C14b_hb 14 1 C14b_frc C14b_A
    C14b_hfrc C14b_hA) (by decide)

end CFSG.LeanEval.Ore.Fi24S
