module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36aH.Final
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36aH.Fcall
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36aH.Fix
public import LeanEval.Ore.Sporadic.Fi24Big.ClsFinal

public section

namespace CFSG.LeanEval.Ore.Fi24S

open Equiv CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.Fi24 CFSG.Sporadic.Th CFSG.Sporadic.Th.Native CFSG.Perm CFSG.Perm.Native CFSG.Sporadic.Fi24.Native CFSG.HardMathSupport.Timmesfeld.SporadicBalance CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Sylow CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three _root_.Timmesfeld.Fi24Cl CFSG.KC.Fi24FixP CFSG.KD.Fi24Base CFSG.KC.Fi24NetPt

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 4000000

set_option maxRecDepth 100000

/-- **Centraliser bound** for the representative with letter word `C36aH_rw`. -/
@[expose] def C36aH_rw : List ℕ := [17, 3, 15, 8, 9, 16, 24, 15, 8]
@[expose] def C36aH_cw : List ℕ := [6, 24, 4, 9, 2, 9, 11, 17, 20, 7, 14, 25, 15, 9, 13, 14, 14, 21, 14, 24, 15, 16, 18, 25, 20, 25]

theorem C36aH_valid : (Fi24Tables.pathR fi24_checks).Valid C36aH_cs := valid_of_chk (by decide +kernel)

theorem C36aH_hb : ∀ j < 6, (Fi24Tables.pathR fi24_checks).ev C36aH_cs j =
    piF (evS (C36aH_cw ++ C36aH_rw ++ invW C36aH_cw).reverse cb[j]!) := by
  intro j hj; interval_cases j <;> decide +kernel

theorem C36aH_h0m : (fun z => (Fi24Tables.pathR fi24_checks).ev C36aH_cs z)^[18] 0 = 0 := by decide +kernel

theorem C36aH_hfrc : ∀ i < 6, ∀ e j, C36aH_frc i = some (e, j) → j < i ∧
    (fun z => (Fi24Tables.pathR fi24_checks).ev C36aH_cs z)^[e] j = i := by
  intro i hi e j h
  interval_cases i
  all_goals first
    | (simp [C36aH_frc, Prod.ext_iff] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨by norm_num, by decide +kernel⟩)
    | (exfalso; simp [C36aH_frc] at h; done)

theorem C36aH_cent : Nat.card (Subgroup.centralizer ({wordElt C36aH_rw} : Set J)) ≤ 432 :=
  le_trans (cent_restricted C36aH_rw C36aH_cw (by decide) (by decide) C36aH_valid C36aH_hb 36 1 C36aH_frc C36aH_A 18 C36aH_F
    (by decide) (c := 504) (by decide) C36aH_fixok C36aH_h0m
    (fun a ha => fixChk_spec (List.all_eq_true.1 C36aH_fchk a ha)) C36aH_hfrc C36aH_hA) (by decide)

end CFSG.LeanEval.Ore.Fi24S
