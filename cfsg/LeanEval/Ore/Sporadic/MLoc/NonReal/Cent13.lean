module

public import CFSG.HardMathSupport.Dickson.BMRows.M11Cent
public import CFSG.HardMathSupport.Dickson.Sec6.I1431SporAux.ThirteenBExports

/-!
# `|C(tGmat) ∩ C(x)| ≤ 2·468` for `x` of order 13 (copy of `M11.card_centralizer_tGmat_inf_le`)
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.NonReal

open CFSG.Monster CFSG.Monster.Generated CFSG.Monster.Existence CFSG.Monster.Tri
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance
  CFSG.HardMathSupport.Dickson.BMRows.M11

theorem card_centralizer_tGmat_inf_le_13
    {x : Gmat} (hx : orderOf x = 13) (hxt : x * tGmat = tGmat * x) :
    Nat.card (Subgroup.centralizer ({tGmat} : Set Gmat) ⊓ Subgroup.centralizer ({x} : Set Gmat) :
      Subgroup Gmat) ≤ 2 * 468 := by
  have hB : ∀ y : CFSG.Blueprint.NativeSporadic.B, orderOf y = 13 →
      Nat.card (Subgroup.centralizer ({y} : Set CFSG.Blueprint.NativeSporadic.B)) ≤ 468 :=
    fun y hy => (CFSG.HardMathSupport.Dickson.Sec6.I1431.b13_exports hy).2
  have hxC : x ∈ cent tGmat := Subgroup.mem_centralizer_singleton_iff.2 hxt
  set x' : cent tGmat := ⟨x, hxC⟩ with hx'def
  have hcard : Nat.card (Subgroup.centralizer ({tGmat} : Set Gmat) ⊓
      Subgroup.centralizer ({x} : Set Gmat) : Subgroup Gmat) =
      Nat.card (Subgroup.centralizer ({x'} : Set (cent tGmat))) := by
    refine Nat.card_congr
      { toFun := fun y => ⟨⟨y.1, (Subgroup.mem_inf.1 y.2).1⟩,
          Subgroup.mem_centralizer_singleton_iff.2
            (Subtype.ext (Subgroup.mem_centralizer_singleton_iff.1 (Subgroup.mem_inf.1 y.2).2))⟩
        invFun := fun y => ⟨y.1.1, Subgroup.mem_inf.2 ⟨y.1.2,
          Subgroup.mem_centralizer_singleton_iff.2
            (congrArg Subtype.val (Subgroup.mem_centralizer_singleton_iff.1 y.2))⟩⟩
        left_inv := fun y => rfl
        right_inv := fun y => rfl }
  rw [hcard]
  haveI := CFSG.Monster.B.Pinned.finite_B
  let e : cent tGmat ⧸ centToCbar.ker ≃* CFSG.Blueprint.NativeSporadic.B :=
    (QuotientGroup.quotientKerEquivOfSurjective _ centToCbar_surjective).trans phiB
  have hmk : orderOf (e (QuotientGroup.mk x')) = 13 := by
    have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
    rw [MulEquiv.orderOf_eq]
    refine orderOf_eq_prime ?_ ?_
    · rw [← QuotientGroup.mk_pow, show (13 : ℕ) = orderOf x' by
        rw [hx'def, Subgroup.orderOf_mk, hx], pow_orderOf_eq_one, QuotientGroup.mk_one]
    · intro h
      rw [QuotientGroup.eq_one_iff] at h
      have h2 : x ∈ Subgroup.zpowers tGmat := by
        rw [← map_ker_centToCbar]
        exact ⟨x', h, rfl⟩
      have h3 := orderOf_dvd_of_mem_zpowers h2
      rw [hx, orderOf_tGmat] at h3
      norm_num at h3
  refine (@card_centralizer_le_mul (cent tGmat) CFSG.Blueprint.NativeSporadic.B _ Units.instGroup
    _ _ centToCbar.ker _ e x').trans (Nat.mul_le_mul ?_ (hB _ hmk))
  rw [← card_ker_centToCbar]
  exact Subgroup.card_le_of_le inf_le_left

end CFSG.LeanEval.Ore.M.NonReal
