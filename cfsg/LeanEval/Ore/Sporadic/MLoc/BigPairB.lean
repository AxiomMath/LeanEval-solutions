module

public import LeanEval.Ore.Sporadic.MLoc.BigPairA
public import CFSG.Monster.SteinbergMBXInvolutionOddCore
public import LeanEval.Ore.Sporadic.MLoc.ExclPrimes

/-!
# `bigpair_of_cent` for `p ∈ {31, 47}`: the remaining hypotheses are discharged

Open inputs: the B-level bound `hB` (`|C_B(s)| ≤ p` for `s ∈ B` of order `p`, i.e. `|C_B| = 31, 47`), and
the 2A·2A product bound `h6` (`IsTwoAGraphData`).
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster CFSG.Monster.Tri CFSG.Monster.Generated CFSG.Monster.Existence CFSG.Blueprint CFSG.Open

theorem not_dvd_twoB_cent {p : ℕ} (hp : p = 31 ∨ p = 47) {t : Gmat} (ht : IsConj xGmat t) :
    ¬ p ∣ Nat.card ↥(Subgroup.centralizer ({t} : Set Gmat)) := by
  have h := (isTwoBCentralizer_Gmat t ht).2.2.2.2.1
  rw [h]
  unfold twoBCentralizerOrder
  rcases hp with rfl | rfl <;> norm_num

theorem sq_not_dvd_Gmat_31_47 {p : ℕ} (hp : p = 31 ∨ p = 47) : ¬ p ^ 2 ∣ Nat.card Gmat := by
  rw [CFSG.YGroups.Y443.natCard_Gmat_eq_monsterOrder]
  rcases hp with rfl | rfl <;> norm_num [monsterOrder]

/-- **`C_M(y_p)` contains no element of prime order `q ≥ 7`, for `p ∈ {31, 47}`** (inputs: `hB`, `h6`). -/
theorem bigpair_31_47 [Finite NativeSporadic.B] {p q : ℕ} (hp31 : p = 31 ∨ p = 47) (hq : q.Prime)
    (hq7 : 7 ≤ q) (hqp : q ≠ p)
    (hB : ∀ s : NativeSporadic.B, orderOf s = p →
      Nat.card ↥(Subgroup.centralizer ({s} : Set NativeSporadic.B)) ≤ p)
    (h6 : ∀ α β : Gmat, IsConj tGmat α → IsConj tGmat β → orderOf (α * β) ≤ 6)
    {g : Gmat} (hgp : p ∣ orderOf g) (hgq : q ∣ orderOf g) : False := by
  have hpp : p.Prime := by rcases hp31 with rfl | rfl <;> norm_num
  have hp2 : p ≠ 2 := by rcases hp31 with rfl | rfl <;> norm_num
  have hBo : p ∣ 2 * monsterBabyOrder := by
    unfold monsterBabyOrder; rcases hp31 with rfl | rfl <;> norm_num
  refine bigpair_of_cent hpp hp2 hq hq7 hqp hBo (sq_not_dvd_Gmat_31_47 hp31) hB ?_ ?_ h6 hgp hgq
  · intro t ht
    exact (Census.generated_group_two_involution_classes t ht).symm
  · intro t ht
    exact not_dvd_twoB_cent hp31 ht

end CFSG.LeanEval.Ore.M
