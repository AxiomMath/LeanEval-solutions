module

public import CFSG.HardMathSupport.Dickson.I271.SporGenR3Aux.TabBThreeA
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BSevenLocal
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BSevenElems
public import LeanEval.Ore.Sporadic.BD.P3A.Decomp

/-!
# P3A: from B-level facts to the base pair `(v₀, w₀)`

* `babyInv_zero_of_isConj`, `babyInv_zero_of_conj_alphaB`: conjugates of the 2A involution `alphaB`.
* `exists_pair_inv`: for `s` of order 3 inverted by a 2A involution `d`, there are vertices `v, w`
  with `w ∈ sphereThree v`, `babyToShat s = clabelS v * clabelS w` and `clabelS w = babyToShat d`.
* `mem_Q_of_commute`: an element of `Shat` commuting with `clabelS v` and `clabelS w` lies in
  `vStab v ⊓ vStab w`.
-/

public section

namespace CFSG.HardMathSupport.Dickson.I271

open CFSG.Open CFSG.Blueprint CFSG.Monster.GMS CFSG.Monster.B CFSG.Monster.Existence
  CFSG.Monster.B.TwoA CFSG.Monster.B.TwoA.Amalgam CFSG.HardMathSupport.Timmesfeld.SporadicBalance
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BSeven
  CFSG.HardMathSupport.Timmesfeld.Coordinator CFSG.HardMathSupport.Timmesfeld.Tables.Census
  CFSG.HardMathSupport.Timmesfeld.Tables.Multiplier CFSG.Yardstones.Md0ec50421ce4

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

theorem babyInv_zero_of_isConj {x y : NativeSporadic.B} (hx : BabyInv 0 x) (h : IsConj x y) :
    BabyInv 0 y := by
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  have e : (MulAut.conj c) x = y := by simpa [MulAut.conj_apply] using hc
  refine ⟨?_, ?_⟩
  · rw [← e, MulEquiv.orderOf_eq]; exact hx.1
  · rw [← e, tabBThree_card_centralizer_equiv]; exact hx.2

theorem babyInv_zero_alphaB : BabyInv 0 alphaB := by
  have P := bSevenElem_parts
  exact babyInv_zero_of_rank_1860 (orderOf_eq_prime P.alpha_sq P.alpha_ne) P.alpha_rank

theorem babyInv_zero_of_conj_alphaB {τ : NativeSporadic.B} (h : IsConj τ alphaB) : BabyInv 0 τ :=
  babyInv_zero_of_isConj babyInv_zero_alphaB h.symm

theorem exists_pair_inv {s d : NativeSporadic.B} (hs : orderOf s = 3)
    (hd : BabyInv 0 d) (hinv : d * s * d⁻¹ = s⁻¹) :
    ∃ v w : CVert, w ∈ sphereThree v ∧ babyToShat s = clabelS v * clabelS w ∧
      clabelS w = babyToShat d := by
  have hcls : ∀ t : NativeSporadic.B, BabyInv 0 t → IsConj t (babyRep 1) := fun t ht =>
    babyTableIII.2 0 t (babyRep 1) ht babyInv_zero_babyRep_one
  obtain ⟨x, hx⟩ := (babyInv_zero_iff_clabelS hcls d).1 hd
  have hs' : orderOf (babyToShat s) = 3 := by
    rw [← hs]
    with_reducible_and_instances exact MulEquiv.orderOf_eq babyToShat s
  have hinv' : clabelS x * babyToShat s * (clabelS x)⁻¹ = (babyToShat s)⁻¹ := by
    rw [hx, ← map_inv, ← map_mul, ← map_mul, hinv, map_inv]
  have hx2 : clabelS x * clabelS x = 1 := by
    have := pow_orderOf_eq_one (clabelS x)
    rwa [orderOf_clabelS, sq] at this
  have hodd : Odd (orderOf (babyToShat s)) := by rw [hs']; decide
  obtain ⟨y, hy⟩ := CTIB.exists_clabelS_eq_of_isConj (isConj_mul_of_inverts_odd hinv' hodd)
  have hsxy : babyToShat s = clabelS y * clabelS x := by rw [hy, mul_assoc, hx2, mul_one]
  have hamb := ambientRootOrbitsHyp
  have hL := labelsInput_of_ambient hamb
  have hdiam := CTIB.dist_le_three_of_inputs hL (outerInput_of_ambient hamb)
    (pathInput_of_ambient hamb) (typeThreeBoundInput_of_ambient hamb)
  refine ⟨y, x, ?_, hsxy, hx⟩
  rcases CTIB.commute_or_three_or_four hdiam hL y x with hc | ⟨hw, -⟩ | ⟨-, h4⟩
  · exfalso
    have h2 : babyToShat s ^ 2 = 1 := by
      rw [hsxy]
      exact CTIB.sq_clabelS_mul_of_commute hc
    have := orderOf_le_of_pow_eq_one (by norm_num) h2
    omega
  · exact hw
  · exfalso
    rw [← hsxy, hs'] at h4
    exact absurd h4 (by norm_num)

theorem clabelS_injective : Function.Injective clabelS := by
  have hamb := ambientRootOrbitsHyp
  have hL := labelsInput_of_ambient hamb
  have hO := outerInput_of_ambient hamb
  have hP := pathInput_of_ambient hamb
  have hT := typeThreeBoundInput_of_ambient hamb
  have hinj0 := CTIB.clabel_injective_of_inputs hL hO hP hT
  exact fun x y h => hinj0 (congrArg Subtype.val h)

theorem mem_vStab_of_commute {v : CVert} {x : Shat} (h : x * clabelS v = clabelS v * x) :
    x ∈ vStab v := by
  rw [mem_vStab]
  apply clabelS_injective
  rw [clabelS_cvMul]
  calc x⁻¹ * clabelS v * x = x⁻¹ * (clabelS v * x) := by rw [mul_assoc]
    _ = x⁻¹ * (x * clabelS v) := by rw [h]
    _ = clabelS v := by rw [inv_mul_cancel_left]

theorem mem_Q_of_commute {v w : CVert} {x : Shat} (h1 : x * clabelS v = clabelS v * x)
    (h2 : x * clabelS w = clabelS w * x) : x ∈ vStab v ⊓ vStab w :=
  Subgroup.mem_inf.2 ⟨mem_vStab_of_commute h1, mem_vStab_of_commute h2⟩

end CFSG.HardMathSupport.Dickson.I271
