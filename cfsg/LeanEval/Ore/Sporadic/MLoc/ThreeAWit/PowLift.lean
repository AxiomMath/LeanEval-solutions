module

public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.Data

/-!
# Coset lift data from one lift with `(yMc y)^o = 1`

If `y` lifts a class of `J` of order `o` divisible by 3 and `(yMc y)^o = 1`, then no `ζ`-translate
`yMc y * ζ^k` has `ζ` in its powers (its order would have to be `3o`), so `LiftDataCoset` exists for any `S`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster CFSG.Monster.Existence CFSG.Monster.Generated CFSG.Monster.Griess CFSG.YGroups
  CFSG.HardMathSupport.Dickson.I271 CFSG.HardMathSupport.Dickson.I271.TabMThreeA

/-- **Coset lift data from a single lift with `(yMc y)^o = 1`.** -/
theorem liftDataCoset_of_pow (hG : Gmat = AutO) (S : MGriess → Prop) (r : CFSG.Sporadic.Fi24.J)
    (y : ↥(commutator (YGroup 4 4 2))) (hconj : IsConj r (yJ y)) (h3 : 3 ∣ orderOf r)
    (hpow : yMc hG y ^ orderOf r = 1) : Nonempty (LiftDataCoset hG S r) := by
  have hc := centralizer_zetaM_eq_range tabBThreeACard_thm hG
  have h := ker_yMc_le hG
  obtain ⟨hζ3, -, hzr, hker⟩ := ker_coverHom_yMc hG h
  have hfin : Finite CFSG.Sporadic.Fi24.J := inferInstance
  have hcentr : ∀ d : ↥(yMc hG).range, (d : MGriess) * zetaM hG = zetaM hG * (d : MGriess) := by
    intro d
    have : (d : MGriess) ∈ Subgroup.centralizer ({zetaM hG} : Set MGriess) := by
      rw [hc]; exact d.2
    exact Subgroup.mem_centralizer_singleton_iff.1 this
  have hz3 : zetaM hG ^ 3 = 1 := by rw [← hζ3]; exact pow_orderOf_eq_one _
  have hopos : 0 < orderOf r := orderOf_pos r
  refine ⟨⟨y, hconj, ?_⟩⟩
  intro k _
  right; right
  intro hmem
  set o := orderOf r with ho
  set ζ' : ↥(yMc hG).range := ⟨zetaM hG, hzr⟩ with hζ'
  have hz1 : coverHom (yMc hG) yJ h ζ' = 1 := (hker _).2 (Subgroup.mem_zpowers _)
  set xK : ↥(yMc hG).range := (yMc hG).rangeRestrict y * ζ' ^ k with hxK
  have hxKc : (xK : MGriess) = yMc hG y * zetaM hG ^ k := by
    simp [hxK, hζ']
  have hθ : coverHom (yMc hG) yJ h xK = yJ y := by
    rw [hxK, map_mul, map_pow, hz1, one_pow, mul_one, coverHom_rangeRestrict]
  have hxo : (yMc hG y * zetaM hG ^ k) ^ o = 1 := by
    have hcm : Commute (yMc hG y) (zetaM hG ^ k) :=
      (show Commute (yMc hG y) (zetaM hG) from hcentr ((yMc hG).rangeRestrict y)).pow_right k
    rw [hcm.mul_pow, hpow, one_mul, ← pow_mul, mul_comm, pow_mul]
    obtain ⟨t, ht⟩ := h3
    rw [ht, pow_mul, hz3, one_pow, one_pow]
  have hfo : IsOfFinOrder (yMc hG y * zetaM hG ^ k) := (isOfFinOrder_iff_pow_eq_one).2 ⟨o, hopos, hxo⟩
  obtain ⟨n, hn⟩ := (hfo.mem_powers_iff_mem_zpowers).2 hmem
  have hnK : xK ^ n = ζ' := by
    apply Subtype.ext
    rw [Subgroup.coe_pow, hxKc]; exact hn
  have hJn : (yJ y) ^ n = 1 := by
    rw [← hθ, ← map_pow, hnK, hz1]
  have hrn : r ^ n = 1 := isConj_pow_eq_one hconj.symm n hJn
  have hon : o ∣ n := orderOf_dvd_of_pow_eq_one hrn
  have : zetaM hG = 1 := by
    obtain ⟨t, ht⟩ := hon
    refine hn.symm.trans ?_
    rw [ht]
    exact (pow_mul (yMc hG y * zetaM hG ^ k) o t).trans (by rw [hxo, one_pow])
  have h1 : orderOf (zetaM hG) = 1 := by rw [this]; exact orderOf_one
  rw [hζ3] at h1
  omega

end CFSG.LeanEval.Ore.M
