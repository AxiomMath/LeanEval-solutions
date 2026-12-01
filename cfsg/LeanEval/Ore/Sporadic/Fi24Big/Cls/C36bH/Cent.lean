module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.Final
public import LeanEval.Ore.Sporadic.Fi24Big.ClsFinal
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.Fcall
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.Fix

public section

namespace CFSG.LeanEval.Ore.Fi24S

open Equiv CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.Fi24 CFSG.Sporadic.Th CFSG.Sporadic.Th.Native CFSG.Perm CFSG.Perm.Native CFSG.Sporadic.Fi24.Native CFSG.HardMathSupport.Timmesfeld.SporadicBalance CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Sylow CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three _root_.Timmesfeld.Fi24Cl CFSG.KC.Fi24FixP CFSG.KD.Fi24Base CFSG.KC.Fi24NetPt

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 4000000

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

/-- **Centraliser bound** for the representative with letter word `C36bH_rw`. -/
@[expose] def C36bH_rw : List ℕ := [2, 18, 17, 22, 12, 18, 8, 24, 0]
@[expose] def C36bH_cw : List ℕ := [4, 6, 25, 16, 3, 13, 11, 19, 20, 4, 10, 19, 21, 14, 8, 14, 22, 24, 15, 20, 15, 16, 19, 21, 25]

theorem C36bH_valid : (Fi24Tables.pathR fi24_checks).Valid C36bH_cs := valid_of_chk (by decide +kernel)

theorem C36bH_hb : ∀ j < 6, (Fi24Tables.pathR fi24_checks).ev C36bH_cs j =
    piF (evS (C36bH_cw ++ C36bH_rw ++ invW C36bH_cw).reverse cb[j]!) := by
  intro j hj; interval_cases j <;> decide +kernel

theorem C36bH_h0m : (fun z => (Fi24Tables.pathR fi24_checks).ev C36bH_cs z)^[18] 0 = 0 := by decide +kernel

theorem C36bH_hfrc : ∀ i < 6, ∀ e j, C36bH_frc i = some (e, j) → j < i ∧
    (fun z => (Fi24Tables.pathR fi24_checks).ev C36bH_cs z)^[e] j = i := by
  intro i hi e j h
  interval_cases i
  all_goals first
    | (simp [C36bH_frc, Prod.ext_iff] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨by norm_num, by decide +kernel⟩)
    | (exfalso; simp [C36bH_frc] at h; done)

theorem C36bH_cent : Nat.card (Subgroup.centralizer ({wordElt C36bH_rw} : Set J)) ≤ 432 :=
  le_trans (cent_restricted C36bH_rw C36bH_cw (by decide) (by decide) C36bH_valid C36bH_hb 36 1 C36bH_frc C36bH_A 18 C36bH_F
    (by decide) (c := 504) (by decide) C36bH_fixok C36bH_h0m
    (fun a ha => fixChk_spec (List.all_eq_true.1 C36bH_fchk a ha)) C36bH_hfrc C36bH_hA) (by decide)

end CFSG.LeanEval.Ore.Fi24S
