module

public import LeanEval.Ore.Sporadic.Fi24K.Model

/-!
# Fi24': fusion bound through `K = M ≅ Fi23`

Transport of Fi23 class data along `fi23EquivM : M ≃* Fi23.J`, the stabiliser identification for
the 306936-point action, and the base-point criterion for conjugation witnesses.
-/

public section

namespace CFSG.LeanEval.Ore.Fi24K

open CFSG.Sporadic.Fi24 CFSG.Sporadic.Fi24.Native CFSG.Sporadic.Th CFSG.Sporadic.Th.Native

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

set_option maxRecDepth 20000

theorem isConj_M_iff (x y : CFSG.Sporadic.Fi23.J) :
    IsConj (fi23EquivM.symm x) (fi23EquivM.symm y) ↔ IsConj x y := by
  rw [isConj_iff, isConj_iff]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fi23EquivM c, ?_⟩
    have := congrArg fi23EquivM hc
    rwa [map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply] at this
  · rintro ⟨c, hc⟩
    refine ⟨fi23EquivM.symm c, ?_⟩
    rw [← map_inv, ← map_mul, ← map_mul, hc]

theorem card_centralizer_M (x : CFSG.Sporadic.Fi23.J) :
    Nat.card (Subgroup.centralizer {fi23EquivM.symm x}) =
      Nat.card (Subgroup.centralizer {x}) := by
  apply Nat.card_congr
  refine Equiv.subtypeEquiv fi23EquivM.toEquiv fun z => ?_
  simp only [Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
  constructor
  · intro h
    show x * fi23EquivM z = fi23EquivM z * x
    have := congrArg fi23EquivM h
    rwa [map_mul, map_mul, MulEquiv.apply_symm_apply] at this
  · intro h
    apply fi23EquivM.injective
    rw [map_mul, map_mul, MulEquiv.apply_symm_apply]
    exact h

/-- The point stabiliser of the 306936-point action is `M`. -/
theorem stabilizer_eq_M : MulAction.stabilizer J root = M := rfl

theorem card_M' : Nat.card M = 4089470473293004800 := card_M

/-- **Fusion bound with Fi23 class data.**  `r j ∈ Fi23.J` pairwise non-conjugate with
`|C(r j)| ≤ c j`; `hk j`: `r j` (viewed in `M ≤ J` via `fi23EquivM.symm`) is `J`-conjugate to `g`. -/
theorem card_centralizer_le_of_fi23 (g : J) {ι : Type*} [Fintype ι] (r : ι → CFSG.Sporadic.Fi23.J)
    (c : ι → ℕ)
    (hne : ∀ i j, i ≠ j → ¬ IsConj (r i) (r j))
    (hc : ∀ j, Nat.card (Subgroup.centralizer {r j}) ≤ c j)
    (hk : ∀ j, IsConj ((fi23EquivM.symm (r j) : M) : J) g)
    (F C : ℕ) (hF : Nat.card {x : Fin 306936 // g • x = x} ≤ F)
    (hpos : 0 < ∑ j, 4089470473293004800 / c j)
    (hFC : F * 4089470473293004800 ≤ C * ∑ j, 4089470473293004800 / c j) :
    Nat.card (Subgroup.centralizer {g}) ≤ C := by
  have hcard := card_M
  have hne' : ∀ i j, i ≠ j → ¬ IsConj (fi23EquivM.symm (r i)) (fi23EquivM.symm (r j)) :=
    fun i j hij h => hne i j hij ((isConj_M_iff _ _).1 h)
  have hc' : ∀ j, Nat.card (Subgroup.centralizer {fi23EquivM.symm (r j)}) ≤ c j := fun j => by
    rw [card_centralizer_M]; exact hc j
  have hpos' : 0 < ∑ j, Nat.card M / c j := by simpa only [hcard] using hpos
  have hFC' : F * Nat.card M ≤ C * ∑ j, Nat.card M / c j := by simpa only [hcard] using hFC
  exact CFSG.LeanEval.Ore.card_centralizer_le (G := J) M g (fun j => fi23EquivM.symm (r j)) c hk
    hne' hc' (root : Fin 306936) stabilizer_eq_M F C hF hpos' hFC'

/-- Conjugation witness criterion: `x k = g x` can be checked on the chain base points. -/
theorem mul_eq_of_base (x k g : J)
    (h : ∀ t < chainBase.size, idx 306936 (x * k) chainBase[t]! = idx 306936 (g * x) chainBase[t]!) :
    x * k = g * x := by
  have : (g * x)⁻¹ * (x * k) = 1 := sep _ fun t ht => by
    rw [idx_mul, h t ht, ← idx_mul, inv_mul_cancel, idx_one]
  rw [inv_mul_eq_one] at this
  exact this.symm

theorem isConj_of_base (x k g : J)
    (h : ∀ t < chainBase.size, idx 306936 (x * k) chainBase[t]! = idx 306936 (g * x) chainBase[t]!) :
    IsConj k g := by
  rw [isConj_iff]
  refine ⟨x, ?_⟩
  calc x * k * x⁻¹ = g * x * x⁻¹ := by rw [mul_eq_of_base x k g h]
    _ = g := mul_inv_cancel_right g x

end CFSG.LeanEval.Ore.Fi24K
