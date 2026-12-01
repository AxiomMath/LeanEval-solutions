module

public import LeanEval.Ore.Sporadic.MLoc.Good3A.Cat
public import LeanEval.Ore.Sporadic.MLoc.Good3A.DataSpecial
public import LeanEval.Ore.Sporadic.MLoc.Good3A.Unrooted
public import LeanEval.Ore.Sporadic.MLoc.Good3AData.Defs
public import LeanEval.Ore.Sporadic.MLoc.Good3AData.P2B
public import LeanEval.Ore.Sporadic.MLoc.Good3AData.C2B

/-!
# Good3A: per-class `LiftDataCoset`, assembled by category

Class lists of the 108 classes of `Fi24′` (`BLUEPRINT-Good3A.md`): `p2bL`, `c2bL` (`Good3AData`),
`centOrdL`, `root7L`, `root11L`, `specialL`, and `unrootedL` (no rooted lift: `Unrooted`).  `data_all` is the hypothesis of `good3A_of_data`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.LeanEval.Ore.Fi24D CFSG.LeanEval.Ore.M.Good3AData

/-- classes whose centraliser in `Fi24′` is cyclic of odd order -/
@[expose] def centOrdL : List (Fin 108) := [57, 73, 74, 87, 88]
/-- classes with a 7-element -/
@[expose] def root7L : List (Fin 108) := [23, 51, 86, 93]
/-- classes with an 11-element -/
@[expose] def root11L : List (Fin 108) := [36, 72]
/-- the special classes 13a (50) and 26a (82) -/
@[expose] def specialL : List (Fin 108) := [50, 82]

theorem classes_cover : ∀ i : Fin 108,
    i ∈ p2bL ∨ i ∈ c2bL ∨ i ∈ centOrdL ∨ i ∈ root7L ∨ i ∈ root11L ∨ i ∈ specialL ∨
      i ∈ unrootedL.map Prod.fst := by
  decide +kernel

theorem p2b_even : ∀ i ∈ p2bL, Even (ordT i) := by decide +kernel

theorem orderOf_rep2 : orderOf (rep 2) = 2 := by rw [rep_orderOf]; decide

/-- the lift data for the P2B classes -/
theorem data_P2B : ∀ i ∈ p2bL,
    Nonempty (LiftDataCoset CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess S3 (rep i)) := by
  intro i hi
  have h := p2b_all i hi
  obtain ⟨k, hk⟩ := p2b_even i hi
  have ho : orderOf (rep i) = k + k := by rw [rep_orderOf]; exact hk
  have hk0 : k ≠ 0 := by
    rintro rfl
    have := orderOf_pos (rep i)
    omega
  have hdiv : ordT i / 2 = k := by omega
  have hord : orderOf (rep i ^ (ordT i / 2)) = 2 := by
    rw [hdiv, orderOf_pow_of_dvd hk0 (by rw [ho]; exact ⟨2, by ring⟩), ho, ← two_mul]
    exact Nat.mul_div_cancel 2 (Nat.pos_of_ne_zero hk0)
  refine coset_of_twoB_comm i _ hord ((Commute.refl _).pow_left _) ?_
  exact isConj_rep2_of_fix' _ hord h

/-- the lift data for the C2B classes -/
theorem data_C2B : ∀ i ∈ c2bL,
    Nonempty (LiftDataCoset CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess S3 (rep i)) := by
  intro i hi
  obtain ⟨c, hc⟩ := c2b_all i hi
  refine coset_of_twoB_comm i (c * rep 2 * c⁻¹) ?_ hc ?_
  · simpa [orderOf_rep2] using MulEquiv.orderOf_eq (MulAut.conj c) (rep 2)
  · exact isConj_iff.2 ⟨c, rfl⟩

theorem centOrd_facts : ∀ i ∈ centOrdL, Odd (cenT i) ∧ cenT i = ordT i := by decide +kernel

theorem data_centOrd : ∀ i ∈ centOrdL,
    Nonempty (LiftDataCoset CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess S3 (rep i)) := by
  intro i hi
  obtain ⟨h1, h2⟩ := centOrd_facts i hi
  exact coset_of_cent_eq_order i h1 (by rw [rep_orderOf]; exact h2)

theorem root7_facts : ∀ i ∈ root7L, 7 ∣ ordT i := by decide +kernel

theorem data_root7 : ∀ i ∈ root7L,
    Nonempty (LiftDataCoset CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess S3 (rep i)) :=
  fun i hi => coset_of_root7 i (by rw [rep_orderOf]; exact root7_facts i hi)

theorem root11_facts : ∀ i ∈ root11L, 11 ∣ ordT i := by decide +kernel

theorem data_root11 : ∀ i ∈ root11L,
    Nonempty (LiftDataCoset CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess S3 (rep i)) :=
  fun i hi => coset_of_root11 i (by rw [rep_orderOf]; exact root11_facts i hi)

/-- all 108 classes -/
theorem data_all : ∀ i : Fin 108,
    Nonempty (LiftDataCoset CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess S3 (rep i)) := by
  intro i
  rcases classes_cover i with h | h | h | h | h | h | h
  · exact data_P2B i h
  · exact data_C2B i h
  · exact data_centOrd i h
  · exact data_root7 i h
  · exact data_root11 i h
  · have : i = 50 ∨ i = 82 := by simpa [specialL] using h
    rcases this with rfl | rfl
    exacts [data_13a, data_26a]
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
    exact data_unrooted p hp

end CFSG.LeanEval.Ore.M
