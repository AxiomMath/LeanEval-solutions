module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C8c.Final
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

/-- **Centraliser bound** for the representative with letter word `C8c_rw`. -/
@[expose] def C8c_rw : List ℕ := [12, 15, 20, 19, 0, 15, 20, 18, 6]
@[expose] def C8c_cw : List ℕ := [4, 9, 6, 20, 22, 6, 13, 19, 15, 9, 11, 14, 12, 15, 20, 15, 13, 24, 18, 24]

theorem C8c_valid : (Fi24Tables.pathR fi24_checks).Valid C8c_cs := valid_of_chk (by decide +kernel)

theorem C8c_hb : ∀ j < 6, (Fi24Tables.pathR fi24_checks).ev C8c_cs j =
    piF (evS (C8c_cw ++ C8c_rw ++ invW C8c_cw).reverse cb[j]!) := by
  intro j hj; interval_cases j <;> decide +kernel

theorem C8c_hfrc : ∀ i < 6, ∀ e j, C8c_frc i = some (e, j) → j < i ∧
    (fun z => (Fi24Tables.pathR fi24_checks).ev C8c_cs z)^[e] j = i := by
  intro i hi e j h
  interval_cases i
  all_goals first
    | (simp [C8c_frc, Prod.ext_iff] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨by norm_num, by decide +kernel⟩)
    | (exfalso; simp [C8c_frc] at h; done)

theorem C8c_cent : Nat.card (Subgroup.centralizer ({wordElt C8c_rw} : Set J)) ≤ 768 :=
  le_trans (cent_plain C8c_rw C8c_cw (by decide) (by decide) C8c_valid C8c_hb 8 1 C8c_frc C8c_A
    C8c_hfrc C8c_hA) (by decide)

end CFSG.LeanEval.Ore.Fi24S
