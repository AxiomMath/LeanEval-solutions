module

public import LeanEval.Ore.Sporadic.HNE.Chain

set_option maxRecDepth 100000

/-!
# `C(2B)`: lower bound `|Gp| ≥ 3686400` and the chain facts for `Gp`
-/

public section

namespace CFSG.LeanEval.Ore.HNE

open CFSG.LeanEval.Ore.Sporadic CFSG.LeanEval.Ore.CertKitBig

theorem fixC4 : ∀ i < 3, ∀ k < (treeD LTab ParT LabT).cnt i, ∀ j < i,
    (treeD LTab ParT LabT).tev i k j = j := by
  have h := fix_ok
  unfold chkFix at h
  simp only [List.all_eq_true, beq_iff_eq, List.mem_range] at h
  intro i hi k hk j hj
  exact h i hi k hk j hj

theorem posC4 : ∀ i < 3, ∀ k < (treeD LTab ParT LabT).cnt i,
    posF PosT i ((treeD LTab ParT LabT).tev i k i) = k := by
  have h := pos_ok
  unfold chkPos at h
  simp only [List.all_eq_true, beq_iff_eq, List.mem_range] at h
  intro i hi k hk
  exact h i hi k hk

theorem transv4 : TransvData Gp4 3 (treeD LTab ParT LabT).cnt ((treeD LTab ParT LabT).tau Gp4) :=
  transvData_of_trees _ treeFacts (by norm_num) fixC4 (posF PosT) posC4

theorem prodC4 : prodC (treeD LTab ParT LabT).cnt 0 3 = 3686400 := by
  show cntT 0 * (cntT 1 * (cntT 2 * 1)) = 3686400
  simp [cntT]

/-- `|Gp| ≥ 3686400` -/
theorem card_Gp4_ge : 3686400 ≤ Nat.card Gp4 := by
  have h := prodC_low transv4 (by norm_num) 3 0 (by norm_num)
  rw [Hset_zero_card, prodC4] at h
  exact h

end CFSG.LeanEval.Ore.HNE
