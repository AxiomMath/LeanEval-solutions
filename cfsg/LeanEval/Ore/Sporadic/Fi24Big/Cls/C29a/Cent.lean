module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.Final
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

/-- **Centraliser bound** for the representative with letter word `C29a_rw`. -/
@[expose] def C29a_rw : List ℕ := [19, 22, 7, 21, 0, 19, 12, 10]
@[expose] def C29a_cw : List ℕ := [5, 8, 20, 4, 0, 4, 20, 5, 20, 8, 4, 8, 12, 18, 15, 8, 8, 12, 14, 22, 14, 14, 12, 15, 25, 18, 25]

theorem C29a_valid : (Fi24Tables.pathR fi24_checks).Valid C29a_cs := valid_of_chk (by decide +kernel)

theorem C29a_hb : ∀ j < 6, (Fi24Tables.pathR fi24_checks).ev C29a_cs j =
    piF (evS (C29a_cw ++ C29a_rw ++ invW C29a_cw).reverse cb[j]!) := by
  intro j hj; interval_cases j <;> decide +kernel

theorem C29a_hfrc : ∀ i < 6, ∀ e j, C29a_frc i = some (e, j) → j < i ∧
    (fun z => (Fi24Tables.pathR fi24_checks).ev C29a_cs z)^[e] j = i := by
  intro i hi e j h
  interval_cases i
  all_goals first
    | (simp [C29a_frc, Prod.ext_iff] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨by norm_num, by decide +kernel⟩)
    | (exfalso; simp [C29a_frc] at h; done)

theorem C29a_cent : Nat.card (Subgroup.centralizer ({wordElt C29a_rw} : Set J)) ≤ 29 :=
  le_trans (cent_plain C29a_rw C29a_cw (by decide) (by decide) C29a_valid C29a_hb 29 1 C29a_frc C29a_A
    C29a_hfrc C29a_hA) (by decide)

end CFSG.LeanEval.Ore.Fi24S
