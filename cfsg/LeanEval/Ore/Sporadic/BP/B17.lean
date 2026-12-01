module

public import LeanEval.Ore.Sporadic.BP.Tight17
public import CFSG.LocalAnalysis.EvenSporadicStandard.Solomon78.BRowW4Final
public import CFSG.Monster.B.CTIB.Rank2158Final

/-!
# B: `¬ 2^4 ∣ |C_B(z)|` for `z` of order 17, modulo `|C_{F4(2)}(y)|` odd for `y` of order 17
-/

public section

set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.BP

open Subgroup CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.Blueprint.NativeSporadic CFSG.Monster.GMS
  CFSG.Monster.Existence

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

theorem k_eq_zero_or_three_of_dvd_17 (k : Fin 4) (h : 17 ∣ babyCentOrder k) : k = 0 ∨ k = 3 := by
  fin_cases k
  · left; rfl
  · norm_num [babyCentOrder] at h
  · norm_num [babyCentOrder] at h
  · right; rfl

theorem babyCentOrder_three : babyCentOrder 3 = 2 ^ 27 * 3 ^ 6 * 5 ^ 2 * 7 ^ 2 * 13 * 17 := rfl

/-- the class-3 involutions: a component `K ≃ F4(2)` of `C(t)` of index 8. -/
theorem class3_component {t : B} (ht : BabyInv 3 t) :
    ∃ K : Subgroup (centralizer ({t} : Set B)), Nonempty (K ≃* adjointGroup Tag.F4 (ZMod 2)) ∧
      Nat.card K = 3311126603366400 := by
  have hconj : IsConj t (babyRep 5) :=
    babyTableIII.2 3 t (babyRep 5) ht babyInv_three_babyRep_five
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, b5, -⟩ :=
    CFSG.Monster.B.CTIB.native_four_involution_classes
  have hrank : Matrix.rank (t.val.val - 1) = 2158 := by
    rw [rank_sub_one_of_isConj hconj]
    exact b5
  obtain ⟨K, -, -, -, he, hKcard, -⟩ :=
    CFSG.Monster.B.CTIB.native_rank_2158_distance_three_product_final.2.2 t ht.1 hrank
  exact ⟨K, he, hKcard⟩


/-- abstract form of `class3_no_two_pow` (kept generic in the ambient group `G` for cheap elaboration). -/
theorem class3_no_two_pow_abs {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) (hp8 : 8 < p)
    {C : Type*} [Group C]
    (hF4 : ∀ y : C, orderOf y = p → ¬ 2 ∣ Nat.card (centralizer ({y} : Set C)))
    {t z : G} (hz : orderOf z = p)
    (htz : t * z = z * t) (Q : Subgroup G) {m : ℕ} (hm : 4 ≤ m) (hQc : Nat.card Q = 2 ^ m)
    (hQt : ∀ q ∈ Q, q * t = t * q) (hQz : ∀ q ∈ Q, q * z = z * q)
    (K : Subgroup (centralizer ({t} : Set G))) (e : K ≃* C) (hidx : K.index ≤ 8) : False := by
  have hzG : z ∈ centralizer ({t} : Set G) := by
    rw [Subgroup.mem_centralizer_singleton_iff]; exact htz.symm
  have hQG : Q ≤ centralizer ({t} : Set G) := by
    intro q hq
    rw [Subgroup.mem_centralizer_singleton_iff]; exact hQt q hq
  have hQ' : Nat.card (Q.subgroupOf (centralizer ({t} : Set G))) = 2 ^ m := by
    rw [← hQc]
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe hQG).toEquiv
  refine no_two_pow_class3_abs K hidx hp hp8 ⟨z, hzG⟩ ?_ ?_
    (Q.subgroupOf (centralizer ({t} : Set G))) hm hQ' ?_
  · rw [← hz]; exact Subgroup.orderOf_mk _ _
  · intro y' hy'
    have h1 : orderOf ((y' : centralizer ({t} : Set G)) : G) = p := by
      have := congrArg (fun w : centralizer ({t} : Set G) => (w : G)) hy'
      simp only at this
      rw [this, hz]
    rw [Subgroup.orderOf_coe, Subgroup.orderOf_coe] at h1
    rw [card_centralizer_eq_of_mulEquiv e y']
    exact hF4 (e y') (by rw [MulEquiv.orderOf_eq]; exact h1)
  · intro q hq
    apply Subtype.ext
    exact hQz (q : G) hq

/-- class-3 involution `t` commuting with `z` of prime order `p > 8`: no subgroup of order `2^m`
(`m ≥ 4`) in `C(t) ∩ C(z)`, given that `F₄(2)` has odd-order centralisers of order-`p` elements. -/
theorem class3_no_two_pow {p : ℕ} (hp : p.Prime) (hp8 : 8 < p)
    (hF4 : ∀ y : adjointGroup Tag.F4 (ZMod 2), orderOf y = p →
      ¬ 2 ∣ Nat.card (centralizer ({y} : Set _)))
    {t z : B} (ht : BabyInv 3 t) (hz : orderOf z = p)
    (htz : t * z = z * t) (Q : Subgroup B) {m : ℕ} (hm : 4 ≤ m) (hQc : Nat.card Q = 2 ^ m)
    (hQt : ∀ q ∈ Q, q * t = t * q) (hQz : ∀ q ∈ Q, q * z = z * q) : False := by
  haveI : Finite B := CFSG.Monster.B.Pinned.finite_B
  obtain ⟨K, ⟨e⟩, hKc⟩ := class3_component ht
  have hGcard : Nat.card (centralizer ({t} : Set B)) = 2 ^ 27 * 3 ^ 6 * 5 ^ 2 * 7 ^ 2 * 13 * 17 := by
    have h1 : Nat.card (centralizer ({t} : Set B)) = babyCentOrder 3 := ht.2
    rw [h1]
    exact babyCentOrder_three
  have hidx : K.index = 8 := by
    have h := Subgroup.index_mul_card K
    rw [hKc, hGcard] at h
    omega
  exact class3_no_two_pow_abs hp hp8 hF4 hz htz Q hm hQc hQt hQz K e hidx.le

end CFSG.LeanEval.Ore.BP
