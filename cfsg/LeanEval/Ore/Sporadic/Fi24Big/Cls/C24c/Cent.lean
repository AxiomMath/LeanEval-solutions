module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.Final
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

/-- **Centraliser bound** for the representative with letter word `C24c_rw`. -/
@[expose] def C24c_rw : List ℕ := [19, 0, 25, 7, 20, 5, 17, 18]
@[expose] def C24c_cw : List ℕ := [24, 23, 2, 12, 0, 21, 22, 15, 6, 9, 23, 11, 23, 11, 9, 24, 14, 13, 18, 14, 24, 19, 25]

theorem C24c_valid : (Fi24Tables.pathR fi24_checks).Valid C24c_cs := valid_of_chk (by decide +kernel)

theorem C24c_hb : ∀ j < 6, (Fi24Tables.pathR fi24_checks).ev C24c_cs j =
    piF (evS (C24c_cw ++ C24c_rw ++ invW C24c_cw).reverse cb[j]!) := by
  intro j hj; interval_cases j <;> decide +kernel

theorem C24c_hfrc : ∀ i < 6, ∀ e j, C24c_frc i = some (e, j) → j < i ∧
    (fun z => (Fi24Tables.pathR fi24_checks).ev C24c_cs z)^[e] j = i := by
  intro i hi e j h
  interval_cases i
  all_goals first
    | (simp [C24c_frc, Prod.ext_iff] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨by norm_num, by decide +kernel⟩)
    | (exfalso; simp [C24c_frc] at h; done)

theorem C24c_cent : Nat.card (Subgroup.centralizer ({wordElt C24c_rw} : Set J)) ≤ 72 :=
  le_trans (cent_plain C24c_rw C24c_cw (by decide) (by decide) C24c_valid C24c_hb 24 1 C24c_frc C24c_A
    C24c_hfrc C24c_hA) (by decide)

end CFSG.LeanEval.Ore.Fi24S
