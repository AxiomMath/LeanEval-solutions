module

public import LeanEval.Ore.Sporadic.HNCls.Basic
public import LeanEval.Ore.Basic
public import CFSG.Sporadic.HNSchreier.Faithful
public import CFSG.Sporadic.HNSchreier.Order

/-!
# HN: the permutation model `PH ≤ Sym(1140000)` and generic transfer lemmas
-/

public section

namespace CFSG.LeanEval.Ore.HND

open CFSG.Sporadic.HNSchreier

instance : Finite PH := Nat.finite_of_card_ne_zero (by rw [card_PH]; norm_num)

theorem card_PH' : Nat.card PH = 273030912000000 := card_PH

/-- conjugate elements have equally many fixed points -/
theorem card_fix_eq_of_isConj {G X : Type*} [Group G] [MulAction G X] {a b : G} (h : IsConj a b) :
    Nat.card {x : X // a • x = x} = Nat.card {x : X // b • x = x} := by
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  refine Nat.card_congr
    { toFun := fun x => ⟨c • x.1, ?_⟩
      invFun := fun y => ⟨c⁻¹ • y.1, ?_⟩
      left_inv := fun x => by ext; simp
      right_inv := fun y => by ext; simp }
  · rw [← hc]
    simp only [mul_smul, inv_smul_smul, x.2]
  · have : a * c⁻¹ = c⁻¹ * b := by rw [← hc]; group
    rw [← mul_smul, this, mul_smul, y.2]

theorem orderOf_conj_eq {M : Type*} [Group M] (a c : M) : orderOf (c * a * c⁻¹) = orderOf a := by
  have := orderOf_injective (MulAut.conj c).toMonoidHom (MulAut.conj c).injective a
  simpa using this

theorem orderOf_eq_of_isConj {M : Type*} [Group M] {a b : M} (h : IsConj a b) :
    orderOf a = orderOf b := by
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  rw [← hc, orderOf_conj_eq]

end CFSG.LeanEval.Ore.HND
