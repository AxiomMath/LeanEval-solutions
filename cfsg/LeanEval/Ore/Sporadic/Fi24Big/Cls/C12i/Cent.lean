module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12i.Final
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

/-- **Centraliser bound** for the representative with letter word `C12i_rw`. -/
@[expose] def C12i_rw : List ℕ := [21, 3, 12, 17, 11, 21, 17, 15]
@[expose] def C12i_cw : List ℕ := [7, 2, 4, 15, 2, 4, 7, 10, 17, 4, 8, 15, 22, 13, 9, 11, 19, 12, 18, 25, 15, 23, 25]

theorem C12i_valid : (Fi24Tables.pathR fi24_checks).Valid C12i_cs := valid_of_chk (by decide +kernel)

theorem C12i_hb : ∀ j < 6, (Fi24Tables.pathR fi24_checks).ev C12i_cs j =
    piF (evS (C12i_cw ++ C12i_rw ++ invW C12i_cw).reverse cb[j]!) := by
  intro j hj; interval_cases j <;> decide +kernel

theorem C12i_hfrc : ∀ i < 6, ∀ e j, C12i_frc i = some (e, j) → j < i ∧
    (fun z => (Fi24Tables.pathR fi24_checks).ev C12i_cs z)^[e] j = i := by
  intro i hi e j h
  interval_cases i
  all_goals first
    | (simp [C12i_frc, Prod.ext_iff] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨by norm_num, by decide +kernel⟩)
    | (exfalso; simp [C12i_frc] at h; done)

theorem C12i_cent : Nat.card (Subgroup.centralizer ({wordElt C12i_rw} : Set J)) ≤ 864 :=
  le_trans (cent_plain C12i_rw C12i_cw (by decide) (by decide) C12i_valid C12i_hb 12 1 C12i_frc C12i_A
    C12i_hfrc C12i_hA) (by decide)

end CFSG.LeanEval.Ore.Fi24S
