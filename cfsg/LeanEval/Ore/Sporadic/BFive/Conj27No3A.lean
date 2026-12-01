module

public import LeanEval.Ore.Sporadic.BD.P3A.Card

/-!
# A `3A` element of `B` (inverted by a 2A involution) has no ninth root

`C_B(x) = ⟨x⟩ × Q` for an order-3 element `x` inverted by a 2A involution (P3A: `tabBThree_decomp`),
so `s ^ 9` for `s ∈ C_B(x)` lies in `Q` and cannot be `x`.
-/

public section

namespace CFSG.HardMathSupport.Dickson.I271

open CFSG.Monster.B CFSG.Monster.B.TwoA CFSG.Monster.B.TwoA.Amalgam CFSG.Blueprint
  CFSG.Monster.GMS CFSG.Monster.Existence

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-- in `Shat`, `x = clabelS v * clabelS w` has no ninth root. -/
theorem shat_no_ninth_root {v w : CVert} (hw : w ∈ sphereThree v) (s : Shat)
    (h : s ^ 9 = clabelS v * clabelS w) : False := by
  obtain ⟨hs, hv, hQ, hdec⟩ := tabBThree_decomp hw
  have hsc : s ∈ Subgroup.centralizer ({clabelS v * clabelS w} : Set Shat) := by
    rw [Subgroup.mem_centralizer_singleton_iff, ← h]
    exact (Commute.pow_right (Commute.refl s) 9).eq
  obtain ⟨k, q, hq, hsq⟩ := hdec s hsc
  have hcomm : Commute ((clabelS v * clabelS w) ^ k) q := by
    refine Commute.pow_left ?_ k
    exact ((hQ q hq).2).symm
  have hx3 : (clabelS v * clabelS w) ^ 3 = 1 := by rw [← hs]; exact pow_orderOf_eq_one _
  have hx9 : ((clabelS v * clabelS w) ^ k) ^ 9 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, show (9 : ℕ) = 3 * 3 by norm_num, pow_mul, hx3, one_pow, one_pow]
  have hq9 : clabelS v * clabelS w = q ^ 9 := by
    rw [← h, hsq, hcomm.mul_pow, hx9, one_mul]
  have hmem : clabelS v * clabelS w ∈ vStab v ⊓ vStab w := by
    rw [hq9]; exact Subgroup.pow_mem _ hq 9
  have hc := ((hQ _ hmem).1).eq
  have hv' : clabelS v * (clabelS v * clabelS w) * (clabelS v)⁻¹ = (clabelS v * clabelS w)⁻¹ := hv
  have h3 : (clabelS v * clabelS w) = (clabelS v * clabelS w)⁻¹ := by
    have : (clabelS v * clabelS w) * clabelS v = clabelS v * (clabelS v * clabelS w) := hc
    rw [← hv', ← this]; group
  have h2 : (clabelS v * clabelS w) ^ 2 = 1 := by
    rw [pow_two]; nth_rewrite 2 [h3]; exact mul_inv_cancel _
  have := orderOf_dvd_of_pow_eq_one h2
  rw [hs] at this; omega

/-- **no ninth roots of `3A` elements**: an order-3 element of `B` inverted by a 2A involution is
not a ninth power. -/
theorem B_no_ninth_root_invA {x : NativeSporadic.B} (hx : orderOf x = 3)
    (h : ∃ d : NativeSporadic.B, BabyInv 0 d ∧ d * x * d⁻¹ = x⁻¹) (s : NativeSporadic.B) :
    s ^ 9 ≠ x := by
  intro hs
  obtain ⟨d, hd, hinv⟩ := h
  obtain ⟨v, w, hw, hvw⟩ := tabBThree_typeThree_of_inverted hx hd hinv
  refine shat_no_ninth_root hw (babyToShat s) ?_
  rw [← hvw, ← hs, map_pow]

end CFSG.HardMathSupport.Dickson.I271
