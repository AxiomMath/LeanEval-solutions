module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.Final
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

/-- **Centraliser bound** for the representative with letter word `C6k_rw`. -/
@[expose] def C6k_rw : List ℕ := [20, 25, 5, 24, 13, 23, 6, 11, 0]
@[expose] def C6k_cw : List ℕ := [0, 7, 24, 16, 2, 15, 10, 25, 9, 7, 15, 8, 22, 14, 10, 13, 13, 23, 14, 14, 18, 21, 18]

theorem C6k_valid : (Fi24Tables.pathR fi24_checks).Valid C6k_cs := valid_of_chk (by decide +kernel)

theorem C6k_hb : ∀ j < 6, (Fi24Tables.pathR fi24_checks).ev C6k_cs j =
    piF (evS (C6k_cw ++ C6k_rw ++ invW C6k_cw).reverse cb[j]!) := by
  intro j hj; interval_cases j <;> decide +kernel

theorem C6k_hfrc : ∀ i < 6, ∀ e j, C6k_frc i = some (e, j) → j < i ∧
    (fun z => (Fi24Tables.pathR fi24_checks).ev C6k_cs z)^[e] j = i := by
  intro i hi e j h
  interval_cases i
  all_goals first
    | (simp [C6k_frc, Prod.ext_iff] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨by norm_num, by decide +kernel⟩)
    | (exfalso; simp [C6k_frc] at h; done)

theorem C6k_cent : Nat.card (Subgroup.centralizer ({wordElt C6k_rw} : Set J)) ≤ 5184 :=
  le_trans (cent_plain C6k_rw C6k_cw (by decide) (by decide) C6k_valid C6k_hb 6 1 C6k_frc C6k_A
    C6k_hfrc C6k_hA) (by decide)

end CFSG.LeanEval.Ore.Fi24S
