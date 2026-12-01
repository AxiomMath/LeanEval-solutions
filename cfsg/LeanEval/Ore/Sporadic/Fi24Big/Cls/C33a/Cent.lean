module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.Final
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

/-- **Centraliser bound** for the representative with letter word `C33a_rw`. -/
@[expose] def C33a_rw : List ℕ := [18, 15, 16, 12, 18, 1, 15, 7]
@[expose] def C33a_cw : List ℕ := [6, 5, 6, 18, 0, 5, 6, 14, 5, 7, 8, 13, 8, 25, 11, 11, 14, 16, 13, 22, 12, 14, 23, 17, 24]

theorem C33a_valid : (Fi24Tables.pathR fi24_checks).Valid C33a_cs := valid_of_chk (by decide +kernel)

theorem C33a_hb : ∀ j < 6, (Fi24Tables.pathR fi24_checks).ev C33a_cs j =
    piF (evS (C33a_cw ++ C33a_rw ++ invW C33a_cw).reverse cb[j]!) := by
  intro j hj; interval_cases j <;> decide +kernel

theorem C33a_hfrc : ∀ i < 6, ∀ e j, C33a_frc i = some (e, j) → j < i ∧
    (fun z => (Fi24Tables.pathR fi24_checks).ev C33a_cs z)^[e] j = i := by
  intro i hi e j h
  interval_cases i
  all_goals first
    | (simp [C33a_frc, Prod.ext_iff] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨by norm_num, by decide +kernel⟩)
    | (exfalso; simp [C33a_frc] at h; done)

theorem C33a_cent : Nat.card (Subgroup.centralizer ({wordElt C33a_rw} : Set J)) ≤ 33 :=
  le_trans (cent_plain C33a_rw C33a_cw (by decide) (by decide) C33a_valid C33a_hb 33 1 C33a_frc C33a_A
    C33a_hfrc C33a_hA) (by decide)

end CFSG.LeanEval.Ore.Fi24S
