module

public import LeanEval.Ore.Sporadic.MLoc.Good3A.Frame
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.OddCoset
import LeanEval.Ore.Sporadic.Fi24D.NonConjPow2
import CFSG.Certificates.Kernel.Common.Harness

/-!
# Good3A: the UNROOTED classes — no lift to `3.Fi24′` has the central `3A`-element `ζ` as a power

CTblLib (`3.F3+`, `tools/gap`): for 22 classes `i` of `J = Fi24′` (17 of odd order, and 18d 30a 36d 42a 60a; all with `3 ∣ o`), the
power `rep i ^ (o/3)` lies in `3a`, `3b` or `3e`, whose lifts all have order 3; hence every lift of `rep i`
has order `o` and `ζ` is not one of its powers. (The odd ones have no commuting `2b` involution; the jcat script had listed all of them as C2B
vacuously.)
Lean: the 3-part class (`PowClass.pow3_isConj` for the 14 odd-centraliser classes of `pow3L`; fixed-point
certificates here for `29 = 9b`, `53 = 15a`, `68 = 21a`, and the even classes `61 = 18d`, `89 = 30a`,
`97 = 36d`, `102 = 42a`, `107 = 60a`), the base lifts `base3`, and
`liftDataCoset_of_pow3`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.LeanEval.Ore.Fi24D CFSG.Sporadic.Fi24 CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt CFSG.KC.Fi24FixP

/-- The extra unrooted classes `(i, c)` (outside `pow3L`): `rep i ^ (ordT i / 3)` is in class `c`. -/
@[expose] def unrootedExtraL : List (Fin 108 × Fin 108) := [(29, 4), (53, 3), (68, 3), (61, 4), (89, 3), (97, 4), (102, 3), (107, 3)]

/-- All unrooted classes `(i, c)`. -/
@[expose] def unrootedL : List (Fin 108 × Fin 108) := pow3L ++ unrootedExtraL

/-- A power `rep i ^ (ordT i / 3)` with the fixed-point count of an order-3 class `c` determined by its
order and fixed points is conjugate to `rep c`. -/
theorem isConj_pow3_of_fix (i c : Fin 108) (hc : OrdFixUnique c) (ho : ordT c = 3)
    (hd : ordT i / 3 * 3 = ordT i) (hpos : 0 < ordT i / 3)
    (hf : Nat.card {x : Fin 306936 // rep i ^ (ordT i / 3) • x = x} = fixT c) :
    IsConj (rep c) (rep i ^ (ordT i / 3)) := by
  have hro : orderOf (rep i) = ordT i := rep_orderOf _
  refine isConj_rep_of_ord_fix c hc _ ?_ hf
  rw [ho, orderOf_pow_of_dvd hpos.ne' (by rw [hro]; exact ⟨3, hd.symm⟩), hro]
  generalize ordT i / 3 = m at hd hpos ⊢
  rw [← hd]
  simp [hpos.ne']

set_option Elab.async false in
/-- fixed points of the cube of `rep 29` (`9b`): those of `3b` -/
theorem pf_29 : Nat.card {x : Fin 306936 // rep 29 ^ (ordT 29 / 3) • x = x} = 1485 := by
  obtain ⟨k, hk⟩ : ∃ k, k = ordT 29 / 3 := ⟨_, rfl⟩
  have hk' : k = 3 := by rw [hk]; decide
  rw [← hk]
  have h : fixOK (planeL CFSG.KD.Fi24Net.NW) (List.replicate k (word 29)).flatten 1485 = true := by
    subst hk'; quickRfl
  exact fix_pow 29 k h

set_option Elab.async false in
/-- fixed points of the 5th power of `rep 53` (`15a`): those of `3a` -/
theorem pf_53 : Nat.card {x : Fin 306936 // rep 53 ^ (ordT 53 / 3) • x = x} = 3240 := by
  obtain ⟨k, hk⟩ : ∃ k, k = ordT 53 / 3 := ⟨_, rfl⟩
  have hk' : k = 5 := by rw [hk]; decide
  rw [← hk]
  have h : fixOK (planeL CFSG.KD.Fi24Net.NW) (List.replicate k (word 53)).flatten 3240 = true := by
    subst hk'; quickRfl
  exact fix_pow 53 k h

set_option Elab.async false in
/-- fixed points of the 7th power of `rep 68` (`21a`): those of `3a` -/
theorem pf_68 : Nat.card {x : Fin 306936 // rep 68 ^ (ordT 68 / 3) • x = x} = 3240 := by
  obtain ⟨k, hk⟩ : ∃ k, k = ordT 68 / 3 := ⟨_, rfl⟩
  have hk' : k = 7 := by rw [hk]; decide
  rw [← hk]
  have h : fixOK (planeL CFSG.KD.Fi24Net.NW) (List.replicate k (word 68)).flatten 3240 = true := by
    subst hk'; quickRfl
  exact fix_pow 68 k h

set_option Elab.async false in
/-- fixed points of the 6th power of `rep 61` (`18d`): those of `3b` -/
theorem pf_61 : Nat.card {x : Fin 306936 // rep 61 ^ (ordT 61 / 3) • x = x} = 1485 := by
  obtain ⟨k, hk⟩ : ∃ k, k = ordT 61 / 3 := ⟨_, rfl⟩
  have hk' : k = 6 := by rw [hk]; decide
  rw [← hk]
  have h : fixOK (planeL CFSG.KD.Fi24Net.NW) (List.replicate k (word 61)).flatten 1485 = true := by
    subst hk'; quickRfl
  exact fix_pow 61 k h

set_option Elab.async false in
/-- fixed points of the 10th power of `rep 89` (`30a`): those of `3a` -/
theorem pf_89 : Nat.card {x : Fin 306936 // rep 89 ^ (ordT 89 / 3) • x = x} = 3240 := by
  obtain ⟨k, hk⟩ : ∃ k, k = ordT 89 / 3 := ⟨_, rfl⟩
  have hk' : k = 10 := by rw [hk]; decide
  rw [← hk]
  have h : fixOK (planeL CFSG.KD.Fi24Net.NW) (List.replicate k (word 89)).flatten 3240 = true := by
    subst hk'; quickRfl
  exact fix_pow 89 k h

set_option Elab.async false in
/-- fixed points of the 12th power of `rep 97` (`36d`): those of `3b` -/
theorem pf_97 : Nat.card {x : Fin 306936 // rep 97 ^ (ordT 97 / 3) • x = x} = 1485 := by
  obtain ⟨k, hk⟩ : ∃ k, k = ordT 97 / 3 := ⟨_, rfl⟩
  have hk' : k = 12 := by rw [hk]; decide
  rw [← hk]
  have h : fixOK (planeL CFSG.KD.Fi24Net.NW) (List.replicate k (word 97)).flatten 1485 = true := by
    subst hk'; quickRfl
  exact fix_pow 97 k h

set_option Elab.async false in
/-- fixed points of the 14th power of `rep 102` (`42a`): those of `3a` -/
theorem pf_102 : Nat.card {x : Fin 306936 // rep 102 ^ (ordT 102 / 3) • x = x} = 3240 := by
  obtain ⟨k, hk⟩ : ∃ k, k = ordT 102 / 3 := ⟨_, rfl⟩
  have hk' : k = 14 := by rw [hk]; decide
  rw [← hk]
  have h : fixOK (planeL CFSG.KD.Fi24Net.NW) (List.replicate k (word 102)).flatten 3240 = true := by
    subst hk'; quickRfl
  exact fix_pow 102 k h

set_option Elab.async false in
/-- fixed points of the 20th power of `rep 107` (`60a`): those of `3a` -/
theorem pf_107 : Nat.card {x : Fin 306936 // rep 107 ^ (ordT 107 / 3) • x = x} = 3240 := by
  obtain ⟨k, hk⟩ : ∃ k, k = ordT 107 / 3 := ⟨_, rfl⟩
  have hk' : k = 20 := by rw [hk]; decide
  rw [← hk]
  have h : fixOK (planeL CFSG.KD.Fi24Net.NW) (List.replicate k (word 107)).flatten 3240 = true := by
    subst hk'; quickRfl
  exact fix_pow 107 k h

/-- The 3-parts of the extra unrooted classes. -/
theorem unrootedExtra_isConj : ∀ p ∈ unrootedExtraL, IsConj (rep p.2) (rep p.1 ^ (ordT p.1 / 3)) := by
  intro p hp
  obtain ⟨i, c⟩ := p
  simp only [unrootedExtraL, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hp
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact isConj_pow3_of_fix _ _ (by decide) (by decide) (by decide) (by decide) (by rw [pf_29]; decide)
  · exact isConj_pow3_of_fix _ _ (by decide) (by decide) (by decide) (by decide) (by rw [pf_53]; decide)
  · exact isConj_pow3_of_fix _ _ (by decide) (by decide) (by decide) (by decide) (by rw [pf_68]; decide)
  · exact isConj_pow3_of_fix _ _ (by decide) (by decide) (by decide) (by decide) (by rw [pf_61]; decide)
  · exact isConj_pow3_of_fix _ _ (by decide) (by decide) (by decide) (by decide) (by rw [pf_89]; decide)
  · exact isConj_pow3_of_fix _ _ (by decide) (by decide) (by decide) (by decide) (by rw [pf_97]; decide)
  · exact isConj_pow3_of_fix _ _ (by decide) (by decide) (by decide) (by decide) (by rw [pf_102]; decide)
  · exact isConj_pow3_of_fix _ _ (by decide) (by decide) (by decide) (by decide) (by rw [pf_107]; decide)

theorem unrootedL_isConj : ∀ p ∈ unrootedL, IsConj (rep p.2) (rep p.1 ^ (ordT p.1 / 3)) := by
  intro p hp
  rcases List.mem_append.1 hp with h | h
  · exact pow3_isConj p h
  · exact unrootedExtra_isConj p h

theorem unrootedL_three_dvd : ∀ p ∈ unrootedL, 3 ∣ ordT p.1 := by
  intro p hp
  rcases List.mem_append.1 hp with h | h
  · exact pow3L_three_dvd p h
  · simp only [unrootedExtraL, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h | h | h <;> subst h <;> decide

theorem unrootedL_base : ∀ p ∈ unrootedL, p.2 = 3 ∨ p.2 = 4 ∨ p.2 = 7 := by
  intro p hp
  rcases List.mem_append.1 hp with h | h
  · exact pow3L_base p h
  · simp only [unrootedExtraL, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h | h | h <;> subst h <;> decide

/-- **UNROOTED classes.** For `(i, c) ∈ unrootedL`, the lift data of `rep i` for `S3`. -/
theorem data_unrooted (p : Fin 108 × Fin 108) (hp : p ∈ unrootedL) :
    Nonempty (LiftDataCoset CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess S3 (rep p.1)) := by
  obtain ⟨yc, hyc, hpow⟩ := base3 p.2 (unrootedL_base p hp)
  have h3 : 3 ∣ orderOf (rep p.1) := by rw [rep_orderOf]; exact unrootedL_three_dvd p hp
  refine liftDataCoset_of_pow3 _ _ _ h3 yc ?_ hpow
  rw [rep_orderOf]
  exact (unrootedL_isConj p hp).symm.trans hyc

end CFSG.LeanEval.Ore.M
