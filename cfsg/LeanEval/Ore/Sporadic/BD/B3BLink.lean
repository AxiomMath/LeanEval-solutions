module

public import LeanEval.Ore.Sporadic.BD.B3B
public import LeanEval.Ore.Sporadic.BD.P3A.Card
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BThreeFi23Census
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BThreeFi23Fuse
public import CFSG.HardMathSupport.Dickson.I271.SporGenR3Aux.TabFi23Cent
public import CFSG.LocalAnalysis.EvenSporadicStandard.Induction.Rows.BabyP2Tables

/-!
# B-3B transport: the link `hlink` for `B`

An order-3 element of `B` that is not inverted by a `BabyInv 0` (2A) involution is conjugate to
`πB t0`, provided `|C_B(πB t0)| = 65303470080` (the 3B centraliser order, from M-3B).
Uses: two classes (`bThree_classes`, `bThreeRc/Rd_holds`), `phiB_t3_zero_inverted` (3A is 2A-inverted),
and the exact 3A centraliser order `card_centralizer_of_invA` (P3A).
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.BD.B3B

open scoped commutatorElement
open CFSG.Blueprint.NativeSporadic CFSG.Monster.GMS
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BThreeFi23

/-- inverted by a 2A involution -/
@[expose] def InvA' (t : B) : Prop := ∃ v : B, BabyInv 0 v ∧ v * t * v⁻¹ = t⁻¹

/-- The property `InvA'` is invariant under conjugation. -/
theorem invA'_conj {a b : B} (h : IsConj a b) (ha : InvA' a) : InvA' b := by
  obtain ⟨c, rfl⟩ := isConj_iff.1 h
  obtain ⟨v, hv, hva⟩ := ha
  refine ⟨c * v * c⁻¹, CFSG.EvenSporadicStandard.Induction.Hyp.babyInv_conj c hv, ?_⟩
  calc c * v * c⁻¹ * (c * a * c⁻¹) * (c * v * c⁻¹)⁻¹ = c * (v * a * v⁻¹) * c⁻¹ := by group
    _ = (c * a * c⁻¹)⁻¹ := by rw [hva]; group

/-- Every element of order 3 in `B` is conjugate to one of the two representatives `φ(t3 0)`, `φ(t3
1)`. -/
theorem two_classes (t : B) (ht : orderOf t = 3) :
    IsConj (phiB (t3 0)) t ∨ IsConj (phiB (t3 1)) t := by
  obtain ⟨i, hi⟩ := bThree_classes t ht
  have hi' := hi.symm
  fin_cases i
  · exact Or.inl hi'
  · exact Or.inr hi'
  · exact Or.inl (bThreeRc_holds.symm.trans hi')
  · exact Or.inr (bThreeRd_holds.symm.trans hi')

/-- The representative `φ(t3 0)` has order 3. -/
theorem t3_zero_order : orderOf (phiB (t3 0)) = 3 := by
  rw [orderOf_injective phiB phiB_injective]
  exact CFSG.HardMathSupport.Dickson.I271.TabFi23.t3_classData.1.1

/-- **hlink for `B`.** -/
theorem hlink_B (tB : B) (htB : orderOf tB = 3)
    (hcard : Nat.card (Subgroup.centralizer ({tB} : Set B)) = 65303470080) :
    ∀ t : B, orderOf t = 3 → ¬ InvA' t → IsConj tB t := by
  refine hlink_of_two_classes InvA' (fun a b h ha => invA'_conj h ha) (phiB (t3 0)) (phiB (t3 1)) tB
    two_classes phiB_t3_zero_inverted htB ?_
  rw [hcard, CFSG.HardMathSupport.Dickson.I271.card_centralizer_of_invA (phiB (t3 0))
    t3_zero_order phiB_t3_zero_inverted]
  norm_num

open CFSG.Monster CFSG.Monster.Tri CFSG.Monster.Generated CFSG.Monster.Existence CFSG.LeanEval.Ore.BM in
theorem orderOf_piB_t0 {t0 : ↥(cent tGmat)} (ht0 : t0 ^ 3 = 1) (ht0ne : t0 ≠ 1) : orderOf (πB t0) = 3 := by
  have h3 : (πB t0) ^ 3 = 1 := by rw [← map_pow, ht0, map_one]
  have hne : πB t0 ≠ 1 := by
    intro h
    have hk : t0 ∈ πB.ker := h
    rw [πB_ker] at hk
    rcases mem_zpowers_of_sq uC_sq hk with h1 | h1
    · exact ht0ne h1
    · apply ht0ne
      have : uC ^ 3 = uC := by rw [pow_succ, uC_sq, one_mul]
      rw [h1] at ht0 ⊢
      rw [this] at ht0
      exact ht0
  exact orderOf_eq_prime h3 hne

open CFSG.Monster CFSG.Monster.Tri CFSG.Monster.Generated CFSG.Monster.Existence CFSG.LeanEval.Ore.BM in
/-- **`hodd3B`, final form.**  Named inputs: the lift `t0`, its centraliser order (M-3B) and `HL`. -/
theorem hodd3B_B (zB : B) (t0 : ↥(cent tGmat)) (ht0 : t0 ^ 3 = 1) (ht0ne : t0 ≠ 1)
    (hcard : Nat.card (Subgroup.centralizer ({πB t0} : Set B)) = 65303470080)
    (HL : ∀ g ∈ Subgroup.centralizer ({t0} : Set ↥(cent tGmat)),
      πB t0 ∈ Subgroup.zpowers (πB g) → Adm zB (πB g) →
      ∃ x y : ↥(cent tGmat), g = ⁅x, y⁆ ∨ g = ⁅x, y⁆ * uC) :
    ∀ t : B, orderOf t = 3 → ¬ InvA' t →
      ∀ g ∈ Subgroup.centralizer ({t} : Set B), t ∈ Subgroup.zpowers g →
        (¬ ∃ k, orderOf g = 3 ^ k) →
        (orderOf g % 2 = 0 → ¬ IsConj (g ^ (orderOf g / 2)) zB) → g ∈ commutatorSet B :=
  hodd3B_of_local zB InvA' t0 ht0 (hlink_B (πB t0) (orderOf_piB_t0 ht0 ht0ne) hcard) HL

end CFSG.LeanEval.Ore.BD.B3B
