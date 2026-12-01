module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21d.Final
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

/-- **Centraliser bound** for the representative with letter word `C21d_rw`. -/
@[expose] def C21d_rw : List ℕ := [6, 16, 6, 7, 10, 8, 2, 2, 6, 16, 6, 7, 10, 8, 2, 2]
@[expose] def C21d_cw : List ℕ := [12, 14, 3, 6, 3, 10, 18, 12, 12, 4, 8, 23, 20, 16, 8, 11, 12, 14, 23, 19, 15, 12, 17, 21, 23, 21, 24]

theorem C21d_valid : (Fi24Tables.pathR fi24_checks).Valid C21d_cs := valid_of_chk (by decide +kernel)

theorem C21d_hb : ∀ j < 6, (Fi24Tables.pathR fi24_checks).ev C21d_cs j =
    piF (evS (C21d_cw ++ C21d_rw ++ invW C21d_cw).reverse cb[j]!) := by
  intro j hj; interval_cases j <;> decide +kernel

theorem C21d_hfrc : ∀ i < 6, ∀ e j, C21d_frc i = some (e, j) → j < i ∧
    (fun z => (Fi24Tables.pathR fi24_checks).ev C21d_cs z)^[e] j = i := by
  intro i hi e j h
  interval_cases i
  all_goals first
    | (simp [C21d_frc, Prod.ext_iff] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨by norm_num, by decide +kernel⟩)
    | (exfalso; simp [C21d_frc] at h; done)

theorem C21d_cent : Nat.card (Subgroup.centralizer ({wordElt C21d_rw} : Set J)) ≤ 42 :=
  le_trans (cent_plain C21d_rw C21d_cw (by decide) (by decide) C21d_valid C21d_hb 21 1 C21d_frc C21d_A
    C21d_hfrc C21d_hA) (by decide)

end CFSG.LeanEval.Ore.Fi24S
