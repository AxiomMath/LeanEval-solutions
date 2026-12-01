module

public import LeanEval.Ore.Sporadic.BD.B3BP.Conj
public import LeanEval.Ore.Sporadic.BD.B3BP.Not3A
public import LeanEval.Ore.Sporadic.BD.B3BP.HCardU
public import LeanEval.Ore.Sporadic.BD.B3BCard
public import LeanEval.Ore.Sporadic.BD.B3BLink
public import LeanEval.Ore.Sporadic.M3B.MainIn
public import LeanEval.Ore.Sporadic.M3B.Leaf.Hlift
public import LeanEval.Ore.Sporadic.M3B.Leaf.HP13
public import LeanEval.Ore.Sporadic.M3B.Leaf.HHxGe
public import LeanEval.Ore.Sporadic.M3B.Leaf.HRat

/-!
# B-3B: the bound `|C_B(D0.t)| ≤ 65303470080` (piece `HC`)

Combines the M-3B data (`|C_{H0}(uH0)| ≤ 2^14·3^13·5`) with the two classes of elements of order 3 in
`B` and `Not3A` (`D0.t` is not in 3A) to bound the centraliser of `D0.t`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.BD.B3B

open CFSG.LeanEval.Ore.B3B CFSG.Blueprint.NativeSporadic CFSG.Monster.GMS
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BThreeFi23

/-- `hlink_B` with only an upper bound on the centraliser order. -/
theorem hlink_B_le (tB : B) (htB : orderOf tB = 3)
    (hcard : Nat.card (Subgroup.centralizer ({tB} : Set B)) ≤ 65303470080) :
    ∀ t : B, orderOf t = 3 → ¬ InvA' t → IsConj tB t := by
  refine hlink_of_two_classes InvA' (fun a b h ha => invA'_conj h ha) (phiB (t3 0)) (phiB (t3 1)) tB
    two_classes phiB_t3_zero_inverted htB ?_
  rw [CFSG.HardMathSupport.Dickson.I271.card_centralizer_of_invA (phiB (t3 0))
    t3_zero_order phiB_t3_zero_inverted]
  have : Nat.card (Subgroup.centralizer ({tB} : Set B)) < 387370509926400 :=
    lt_of_le_of_lt hcard (by norm_num)
  omega

open CFSG.Monster CFSG.Monster.Tri CFSG.Monster.Generated CFSG.Monster.Existence CFSG.LeanEval.Ore.BM in
/-- `exists_t0` with `≤` in the hypothesis and the conclusion. -/
theorem exists_t0_le (c u0 tbw : Gmat) (H0 : Subgroup Gmat)
    (hH0 : Subgroup.centralizer ({tbw} : Set Gmat) = H0) (hu0H : u0 ∈ H0)
    (hc : c * tGmat * c⁻¹ = u0) (ht3 : tbw ^ 3 = 1) (ht1 : tbw ≠ 1)
    (hcardu : Nat.card ↥(H0 ⊓ Subgroup.centralizer ({u0} : Set Gmat)) ≤ 2 ^ 14 * 3 ^ 13 * 5) :
    ∃ t0 : ↥(cent tGmat), t0 ^ 3 = 1 ∧ t0 ≠ 1 ∧
      Nat.card ↥(Subgroup.centralizer ({πB t0} : Set CFSG.Blueprint.NativeSporadic.B)) ≤ 65303470080 := by
  have hu0 : tGmat = c⁻¹ * u0 * c := by rw [← hc]; group
  have hcomm : u0 * tbw = tbw * u0 := by
    rw [← hH0] at hu0H
    exact Subgroup.mem_centralizer_singleton_iff.1 hu0H
  have hmem : c⁻¹ * tbw * c ∈ cent tGmat := by
    rw [Subgroup.mem_centralizer_singleton_iff, hu0]
    calc c⁻¹ * tbw * c * (c⁻¹ * u0 * c) = c⁻¹ * (tbw * u0) * c := by group
      _ = c⁻¹ * (u0 * tbw) * c := by rw [hcomm]
      _ = (c⁻¹ * u0 * c) * (c⁻¹ * tbw * c) := by group
  set t0 : ↥(cent tGmat) := ⟨c⁻¹ * tbw * c, hmem⟩ with ht0
  have ht03 : t0 ^ 3 = 1 := by
    apply Subtype.ext
    show (c⁻¹ * tbw * c) ^ 3 = 1
    have := conj_pow (a := c⁻¹) (b := tbw) (i := 3)
    simp only [inv_inv] at this
    rw [this, ht3]; group
  refine ⟨t0, ht03, ?_, ?_⟩
  · intro h
    apply ht1
    have h' := congrArg Subtype.val h
    have : c⁻¹ * tbw * c = 1 := h'
    calc tbw = c * (c⁻¹ * tbw * c) * c⁻¹ := by group
      _ = 1 := by rw [this]; group
  · have hq := card_cent_quot πB πB_surj πB_ker uC_sq uC_ne_one uC_central ht03
    have h1 := card_cent_in_cent tGmat t0
    have h2 : Nat.card ↥(Subgroup.centralizer ({t0.1} : Set Gmat) ⊓ Subgroup.centralizer ({tGmat} : Set Gmat)) =
        Nat.card ↥(H0 ⊓ Subgroup.centralizer ({u0} : Set Gmat)) := by
      have e1 : (t0.1 : Gmat) = c⁻¹ * tbw * c := rfl
      rw [e1, hu0, card_cent_inf_conj c tbw u0, hH0]
    have h3 := h1.trans h2
    rw [h3] at hq
    omega

open CFSG.Monster CFSG.Monster.Tri CFSG.Monster.Generated CFSG.Monster.Existence CFSG.LeanEval.Ore.BM
  CFSG.LeanEval.Ore.M3B CFSG.AGLEmbedding.Norton.MON5_7 in
/-- **`hC` for `D0`**: `|C_B(D0.t)| ≤ 65303470080`, via the M-3B data and the two order-3 classes. -/
theorem hC_D0 : HCStmt D0 := by
  have hI : MainIn bridge_holds := M3B.mainIn_of M3B.leaf_hlift M3B.leaf_hP13 M3B.leaf_hHx_ge M3B.leaf_hrat
  obtain ⟨c, hc⟩ := uH0_conj_tGmat
  obtain ⟨t0, ht3, ht1, hcard⟩ := exists_t0_le c⁻¹ uH0 tbw H0 hI.eq (uH0_mem bridge_holds)
    (by rw [inv_inv]; exact (by rw [← hc]; group)) M3B.tbw_pow_three tbw_ne_one (card_H0_cent_uH0_le (uH0_mem bridge_holds) hI.hker)
  have hl := hlink_B_le (πB t0) (orderOf_piB_t0 ht3 ht1) hcard D0.t D0.orderOf_t not_invA'_D0
  rw [HCStmt, ← card_centralizer_of_isConj hl]
  exact hcard

end CFSG.LeanEval.Ore.BD.B3B
