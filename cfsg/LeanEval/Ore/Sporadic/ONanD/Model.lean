module

public import CFSG.Sporadic.ON.Lines
public import LeanEval.Ore.Sporadic.FixKit.ONJMain
public import LeanEval.Ore.Basic
public import LeanEval.Ore.Sporadic.ClassPartition
public import LeanEval.Ore.Sporadic.Fusion.Cert

/-!
# O'Nan: the model `J ≤ GL(154, F₃)`, the line action and the point stabiliser `H = L₃(7):2`
-/

public section

namespace CFSG.LeanEval.Ore.ONanD

open CFSG.Sporadic.ON

/-- the model group -/
theorem card_J' : Nat.card J = 460815505920 := CFSG.Sporadic.ON.card_J

instance : Finite J := Nat.finite_of_card_ne_zero (by rw [card_J']; norm_num)

/-- stabiliser of line `0` -/
noncomputable abbrev H : Subgroup J := MulAction.stabilizer J line0

theorem card_H : Nat.card H = 3753792 := card_stabilizer_line0

/-- evaluation of a word in the FixKit letters (`0 = ga`, `1 = ga⁻¹`, `2 = gb`, `3 = gb⁻¹`), left to right -/
@[expose] noncomputable def evalWord (w : List ℕ) : J := (w.map FixKit.ONJ.letterJ).prod

theorem orderOf_conj_eq {M : Type*} [Group M] (a c : M) : orderOf (c * a * c⁻¹) = orderOf a := by
  have := orderOf_injective (MulAut.conj c).toMonoidHom (MulAut.conj c).injective a
  simpa using this

/-- conjugate elements have equally many fixed lines -/
theorem card_fix_eq_of_isConj {a b : J} (h : IsConj a b) :
    Nat.card {x : Fin 122760 // a • x = x} = Nat.card {x : Fin 122760 // b • x = x} := by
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

/-- transfer along a conjugating element: `|C(h g h⁻¹)| = |C(g)|` -/
theorem card_centralizer_conj {M : Type*} [Group M] (g h : M) :
    Nat.card (Subgroup.centralizer {h * g * h⁻¹}) = Nat.card (Subgroup.centralizer {g}) := by
  refine Nat.card_congr (Equiv.subtypeEquiv (MulAut.conj h⁻¹).toEquiv fun z => ?_)
  simp only [Subgroup.mem_centralizer_singleton_iff, MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe,
    MulAut.conj_apply]
  constructor
  · intro hz
    calc h⁻¹ * z * h⁻¹⁻¹ * g = h⁻¹ * (z * (h * g * h⁻¹)) * h := by group
      _ = h⁻¹ * ((h * g * h⁻¹) * z) * h := by rw [hz]
      _ = g * (h⁻¹ * z * h⁻¹⁻¹) := by group
  · intro hz
    calc z * (h * g * h⁻¹) = h * ((h⁻¹ * z * h⁻¹⁻¹) * g) * h⁻¹ := by group
      _ = h * (g * (h⁻¹ * z * h⁻¹⁻¹)) * h⁻¹ := by rw [hz]
      _ = (h * g * h⁻¹) * z := by group

end CFSG.LeanEval.Ore.ONanD
