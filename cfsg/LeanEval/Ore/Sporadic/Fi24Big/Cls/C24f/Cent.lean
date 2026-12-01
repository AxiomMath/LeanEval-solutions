module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24f.Final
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

/-- **Centraliser bound** for the representative with letter word `C24f_rw`. -/
@[expose] def C24f_rw : List ℕ := [7, 8, 3, 25, 19, 5, 11, 9]
@[expose] def C24f_cw : List ℕ := [11, 12, 0, 19, 3, 9, 5, 21, 23, 7, 15, 21, 25, 22, 8, 13, 16, 14, 23, 21, 14, 18, 23, 18, 24]

theorem C24f_valid : (Fi24Tables.pathR fi24_checks).Valid C24f_cs := valid_of_chk (by decide +kernel)

theorem C24f_hb : ∀ j < 6, (Fi24Tables.pathR fi24_checks).ev C24f_cs j =
    piF (evS (C24f_cw ++ C24f_rw ++ invW C24f_cw).reverse cb[j]!) := by
  intro j hj; interval_cases j <;> decide +kernel

theorem C24f_hfrc : ∀ i < 6, ∀ e j, C24f_frc i = some (e, j) → j < i ∧
    (fun z => (Fi24Tables.pathR fi24_checks).ev C24f_cs z)^[e] j = i := by
  intro i hi e j h
  interval_cases i
  all_goals first
    | (simp [C24f_frc, Prod.ext_iff] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨by norm_num, by decide +kernel⟩)
    | (exfalso; simp [C24f_frc] at h; done)

theorem C24f_cent : Nat.card (Subgroup.centralizer ({wordElt C24f_rw} : Set J)) ≤ 48 :=
  le_trans (cent_plain C24f_rw C24f_cw (by decide) (by decide) C24f_valid C24f_hb 24 1 C24f_frc C24f_A
    C24f_hfrc C24f_hA) (by decide)

end CFSG.LeanEval.Ore.Fi24S
