module

public import LeanEval.Ore.Sporadic.MLoc.L5B.Inputs
public import LeanEval.Ore.Sporadic.MLoc.Exist
public import CFSG.HardMathSupport.Dickson.I271.SporGenR3Aux.MonsterFiveBGood
public import CFSG.Milestones.CL_LIT_Monster_existence_Griess_Conway

/-!
# The 5-classification of `Gmat`: discharges `H_5class_stmt`

* (b) two elements of order 5 inverted by 2A involutions are conjugate: in a group with the
  Monster existence data, an involution `α` inverting `y` (order 5) gives `β = αy = y² α y⁻²`
  another 2A involution, `y = αβ` is a product of two 2A involutions of order 5, hence in the
  graph class `c 7` (the only class of order 5);
* (a) otherwise `M5BClass`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.L5B

open CFSG.Monster.Generated CFSG.Monster.Existence CFSG.Open

/-- Conjugate elements have equal order. -/
theorem orderOf_eq_of_conj {X : Type*} [Group X] {a b : X} (h : IsConj a b) :
    orderOf a = orderOf b := by
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  have := MulEquiv.orderOf_eq (MulAut.conj c) a
  rw [MulAut.conj_apply, hc] at this
  exact this.symm

section Generic

variable {G : Type} [Group G]

/-- an involution of class 2A (here: with `17 ∣ |C|`) inverting `y` -/
@[expose] def TwoAInv (y : G) : Prop :=
  ∃ α : G, orderOf α = 2 ∧ 17 ∣ Nat.card ↥(cent α) ∧ α * y * α⁻¹ = y⁻¹

/-- Under the Monster existence statement there is `c` such that every order-5 element inverted by a `2A` involution is conjugate to `c` (namely `c 7` of the generating graph). -/
theorem conj_c7 (hE : MonsterExistenceStatement G) :
    ∃ c : G, ∀ y : G, orderOf y = 5 → TwoAInv y → IsConj y c := by
  obtain ⟨-, a, z, ha2, hz2, haz, hcls, hA, hZ, hgraph⟩ := hE
  obtain ⟨-, c, -, -, -, -, hord, hprod, -⟩ := hgraph
  refine ⟨c 7, ?_⟩
  rintro y hy ⟨α, hα2, h17, hinv⟩
  have hαα : α * α = 1 := by
    have := pow_orderOf_eq_one α; rwa [hα2, sq] at this
  have hα1 : α⁻¹ = α := inv_eq_of_mul_eq_one_right hαα
  have hy5 : y ^ 5 = 1 := by rw [← hy]; exact pow_orderOf_eq_one y
  have hconj : IsConj a α := by
    rcases hcls α hα2 with h | h
    · exact h
    · exact absurd h17 (hZ α h).2.2.2.2.2
  have e1 : α * y * α = y⁻¹ := by rwa [hα1] at hinv
  have e2 : y * α = α * y⁻¹ := by
    calc y * α = (α * α) * y * α := by rw [hαα, one_mul]
      _ = α * (α * y * α) := by simp only [mul_assoc]
      _ = α * y⁻¹ := by rw [e1]
  have e3 : y ^ 2 * α = α * y⁻¹ * y⁻¹ := by
    calc y ^ 2 * α = y * (y * α) := by rw [sq, mul_assoc]
      _ = y * (α * y⁻¹) := by rw [e2]
      _ = (y * α) * y⁻¹ := by group
      _ = α * y⁻¹ * y⁻¹ := by rw [e2]
  have e4 : y ^ 2 * α * (y ^ 2)⁻¹ = α * y := by
    rw [e3]
    calc α * y⁻¹ * y⁻¹ * (y ^ 2)⁻¹ = α * ((y ^ 5)⁻¹ * y) := by group
      _ = α * y := by rw [hy5]; simp
  have hβ : IsConj a (α * y) := hconj.trans (isConj_iff.2 ⟨y ^ 2, e4⟩)
  obtain ⟨i, hi⟩ := hprod α (α * y) hconj hβ
  have hαy : α * (α * y) = y := by rw [← mul_assoc, hαα, one_mul]
  rw [hαy] at hi
  have ho := orderOf_eq_of_conj hi
  rw [hy, hord i] at ho
  have : i = 7 := by
    revert ho
    fin_cases i <;> simp [suborbitClassOrder]
  rw [this] at hi
  exact hi

end Generic


open CFSG.HardMathSupport.Timmesfeld.SporadicBalance CFSG.HardMathSupport.Dickson.I271

/-- transport of `TwoAInv` along `eG : MGriess ≃* Gmat` -/
theorem twoAInv_of_inverted {y : Gmat} (hI : InvertedByTwoA y) : TwoAInv (eG.symm y) := by
  obtain ⟨α, hα2, hcard, hinv⟩ := hI
  refine ⟨eG.symm α, by rw [MulEquiv.orderOf_eq, hα2], ?_, ?_⟩
  · have := card_centralizer_mulEquiv_apply eG.symm α
    change 17 ∣ Nat.card ↥(Subgroup.centralizer ({eG.symm α} : Set MGriess))
    rw [this, hcard]
    norm_num [monsterBabyOrder]
  · have := congrArg eG.symm hinv
    simpa using this

/-- **single class 5A**: two elements of order 5 of `Gmat` inverted by 2A involutions are conjugate -/
theorem fiveA_conj {y y' : Gmat} (hy : orderOf y = 5) (hy' : orderOf y' = 5)
    (hI : InvertedByTwoA y) (hI' : InvertedByTwoA y') : IsConj y y' := by
  obtain ⟨c, hc⟩ := conj_c7 CFSG.Milestones.cl_lit_monster_existence_griess_conway
  have h1 := hc (eG.symm y) (by rw [MulEquiv.orderOf_eq, hy]) (twoAInv_of_inverted hI)
  have h2 := hc (eG.symm y') (by rw [MulEquiv.orderOf_eq, hy']) (twoAInv_of_inverted hI')
  obtain ⟨d, hd⟩ := isConj_iff.1 (h1.trans h2.symm)
  have h3 := congrArg eG hd
  simp only [map_mul, map_inv, MulEquiv.apply_symm_apply] at h3
  exact isConj_iff.2 ⟨eG d, h3⟩

/-- **`H_5class`**, from `M5BClass` and the uniqueness of 5A. -/
theorem h5class_holds : H_5class_stmt := by
  intro y hy hnot
  by_cases hI : InvertedByTwoA y
  · exfalso
    apply hnot
    have ht5 : Is5A t5A := pick_spec M_ex5A_proof
    exact fiveA_conj ht5.1 hy ht5.2 hI
  · obtain ⟨j, -, hj⟩ := MonsterFiveB.m5bClass_of_certs y hy hI
    exact ⟨j, hj.symm⟩

end CFSG.LeanEval.Ore.M.L5B
