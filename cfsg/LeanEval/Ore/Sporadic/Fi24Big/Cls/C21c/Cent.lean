module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21c.Final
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

/-- **Centraliser bound** for the representative with letter word `C21c_rw`. -/
@[expose] def C21c_rw : List ℕ := [6, 16, 6, 7, 10, 8, 2, 2]
@[expose] def C21c_cw : List ℕ := [22, 18, 10, 4, 3, 7, 12, 15, 22, 5, 11, 19, 22, 21, 10, 12, 18, 14, 14, 23, 14, 12, 19, 21, 23, 25]

theorem C21c_valid : (Fi24Tables.pathR fi24_checks).Valid C21c_cs := valid_of_chk (by decide +kernel)

theorem C21c_hb : ∀ j < 6, (Fi24Tables.pathR fi24_checks).ev C21c_cs j =
    piF (evS (C21c_cw ++ C21c_rw ++ invW C21c_cw).reverse cb[j]!) := by
  intro j hj; interval_cases j <;> decide +kernel

theorem C21c_hfrc : ∀ i < 6, ∀ e j, C21c_frc i = some (e, j) → j < i ∧
    (fun z => (Fi24Tables.pathR fi24_checks).ev C21c_cs z)^[e] j = i := by
  intro i hi e j h
  interval_cases i
  all_goals first
    | (simp [C21c_frc, Prod.ext_iff] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨by norm_num, by decide +kernel⟩)
    | (exfalso; simp [C21c_frc] at h; done)

theorem C21c_cent : Nat.card (Subgroup.centralizer ({wordElt C21c_rw} : Set J)) ≤ 42 :=
  le_trans (cent_plain C21c_rw C21c_cw (by decide) (by decide) C21c_valid C21c_hb 21 1 C21c_frc C21c_A
    C21c_hfrc C21c_hA) (by decide)

end CFSG.LeanEval.Ore.Fi24S
