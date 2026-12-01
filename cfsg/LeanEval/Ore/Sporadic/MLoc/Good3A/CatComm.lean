module

public import LeanEval.Ore.Sporadic.MLoc.Good3A.CatTwoB
public import CFSG.Monster.Existence.TwoB

/-!
# Good3A: classes commuting with a `2b` involution (P2B / C2B; leaf, `BLUEPRINT-Good3A.md`)
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster CFSG.Monster.Existence CFSG.Monster.Generated CFSG.Monster.Griess CFSG.YGroups
  CFSG.HardMathSupport.Dickson.I271 CFSG.HardMathSupport.Dickson.I271.TabMThreeA
  CFSG.LeanEval.Ore.Fi24D

private theorem cent_xGmat_le_HmatG' : Subgroup.centralizer ({xGmat} : Set Gmat) ≤ HmatG := by
  intro g hg
  have : g.1 ∈ (cent xGmat).map Gmat.subtype := ⟨g, hg, rfl⟩
  rw [map_cent_xGmat] at this
  exact Subgroup.mem_subgroupOf.2 this

/-- **P2B / C2B lemma**: if `rep i` commutes with an involution `w` of the 2b class, then the lifts of `rep i`
all satisfy `¬ S3` (a power of the lift is `M`-2B and commutes with it) : `LiftDataCoset` exists. -/
theorem coset_of_twoB_comm (i : Fin 108) (w : CFSG.Sporadic.Fi24.J) (hw : orderOf w = 2)
    (hc : Commute w (rep i)) (h2b : IsConj (rep 2) w) :
    Nonempty (LiftDataCoset CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess S3 (rep i)) := by
  have hG := CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess
  have hc' := centralizer_zetaM_eq_range tabBThreeACard_thm hG
  have h := ker_yMc_le hG
  obtain ⟨hζ3, -, hzr, hker⟩ := ker_coverHom_yMc hG h
  have hcentr : ∀ d : ↥(yMc hG).range, (d : MGriess) * zetaM hG = zetaM hG * (d : MGriess) := by
    intro d
    have : (d : MGriess) ∈ Subgroup.centralizer ({zetaM hG} : Set MGriess) := by
      rw [hc']; exact d.2
    exact Subgroup.mem_centralizer_singleton_iff.1 this
  have hz3 : zetaM hG ^ 3 = 1 := by rw [← hζ3]; exact pow_orderOf_eq_one _
  obtain ⟨y, hy⟩ := yJ_surjective (rep i)
  obtain ⟨v, hv⟩ := yJ_surjective w
  set a : ↥(yMc hG).range := (yMc hG).rangeRestrict y with ha
  set b : ↥(yMc hG).range := (yMc hG).rangeRestrict v with hb
  have hθa : coverHom (yMc hG) yJ h a = rep i := by rw [ha, coverHom_rangeRestrict, hy]
  have hθb : coverHom (yMc hG) yJ h b = w := by rw [hb, coverHom_rangeRestrict, hv]
  have hzc : ∀ (d : ↥(yMc hG).range) (m : ℤ), Commute (d : MGriess) (zetaM hG ^ m) := fun d m =>
    Commute.zpow_right (show Commute (d : MGriess) (zetaM hG) from hcentr d) m
  have hA : (a : MGriess) = yMc hG y := rfl
  have hB : (b : MGriess) = yMc hG v := rfl
  -- the commutator of `b` and `a` lies in `⟨ζ⟩`
  have hcomm : ((b * a * b⁻¹ * a⁻¹ : ↥(yMc hG).range) : MGriess) ∈ Subgroup.zpowers (zetaM hG) := by
    apply (hker _).1
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, hθa, hθb]
    have := hc.eq
    simp only [mul_assoc, mul_inv_eq_one]
    rw [← mul_assoc, this]; group
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 hcomm
  have hb2 : ((b ^ 2 : ↥(yMc hG).range) : MGriess) ∈ Subgroup.zpowers (zetaM hG) := by
    apply (hker _).1
    rw [map_pow, hθb, ← hw, pow_orderOf_eq_one]
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 hb2
  have hj' : zetaM hG ^ j = (b : MGriess) * a * (b : MGriess)⁻¹ * (a : MGriess)⁻¹ := by
    rw [hj]; simp
  have hm' : zetaM hG ^ m = (b : MGriess) * b := by rw [hm, pow_two]; rfl
  have hBA : (b : MGriess) * a = zetaM hG ^ j * (a * b) := by
    rw [hj']; group
  have hBc : (b : MGriess) * zetaM hG ^ j = zetaM hG ^ j * b := (hzc b j).eq.symm ▸ rfl
  -- ζ^(2j) = 1
  have h2j : zetaM hG ^ (2 * j) = 1 := by
    have e1 : (b : MGriess) * b * a = a * (b * b) := by
      rw [← hm']; exact (hzc a m).eq.symm
    have e2 : (b : MGriess) * b * a = zetaM hG ^ j * zetaM hG ^ j * (a * (b * b)) := by
      calc (b : MGriess) * b * a = b * (b * a) := by group
        _ = b * (zetaM hG ^ j * (a * b)) := by rw [hBA]
        _ = (b * zetaM hG ^ j) * (a * b) := by group
        _ = zetaM hG ^ j * (b * (a * b)) := by rw [hBc]; group
        _ = zetaM hG ^ j * ((b * a) * b) := by group
        _ = zetaM hG ^ j * ((zetaM hG ^ j * (a * b)) * b) := by rw [hBA]
        _ = _ := by group
    rw [e1] at e2
    have e3 : zetaM hG ^ j * zetaM hG ^ j = 1 := by
      exact mul_eq_right.1 e2.symm
    rw [← zpow_add, ← two_mul] at e3
    exact e3
  have hj1 : zetaM hG ^ j = 1 := by
    have h3 : zetaM hG ^ (3 * j) = 1 := by rw [zpow_mul, show (zetaM hG) ^ (3 : ℤ) = 1 by simpa using hz3, one_zpow]
    have : zetaM hG ^ j = zetaM hG ^ (3 * j) * (zetaM hG ^ (2 * j))⁻¹ := by
      rw [← zpow_neg, ← zpow_add]; congr 1; ring
    rw [this, h3, h2j]; simp
  have hbaC : (b : MGriess) * a = a * b := by rw [hBA, hj1, one_mul]
  obtain ⟨n, hn2, c, hcn⟩ := twoB_lift v (by rw [hv]; exact h2b)
  refine ⟨⟨y, by rw [hy], fun k _ => Or.inr (Or.inl fun hS => ?_)⟩⟩
  refine hS.2.1 (eG.symm c) ?_
  have hcom : Commute (yMc hG v ^ n) (yMc hG y * zetaM hG ^ k) := by
    refine Commute.pow_left (Commute.mul_right (show Commute (yMc hG v) (yMc hG y) from hbaC) ?_) n
    exact (show Commute (b : MGriess) (zetaM hG) from hcentr b).pow_right k
  have e : eG (yMc hG v ^ n) * eG (yMc hG y * zetaM hG ^ k) =
      eG (yMc hG y * zetaM hG ^ k) * eG (yMc hG v ^ n) := by
    rw [← map_mul, ← map_mul, hcom.eq]
  apply cent_xGmat_le_HmatG'
  rw [Subgroup.mem_centralizer_singleton_iff, map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply,
    ← hcn]
  generalize eG (yMc hG v ^ n) = P at e ⊢
  generalize eG (yMc hG y * zetaM hG ^ k) = Q at e ⊢
  calc c * Q * c⁻¹ * (c * P * c⁻¹) = c * (Q * P) * c⁻¹ := by group
    _ = c * (P * Q) * c⁻¹ := by rw [e]
    _ = _ := by group

/-- special case of `coset_of_twoB_comm`: the half-order power of `rep i` is 2b -/
theorem coset_of_pow_twoB (i : Fin 108) (h : IsConj (rep 2) (rep i ^ (ordT i / 2)))
    (hev : Even (ordT i)) :
    Nonempty (LiftDataCoset CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess S3 (rep i)) := by
  have ho : orderOf (rep i) = ordT i := rep_orderOf i
  have h2 : 2 ∣ orderOf (rep i) := by rw [ho]; exact even_iff_two_dvd.1 hev
  have hne : orderOf (rep i) ≠ 0 := (orderOf_pos _).ne'

  refine coset_of_twoB_comm i (rep i ^ (ordT i / 2)) ?_ ((Commute.refl _).pow_left _) h
  rw [← ho]; exact orderOf_pow_orderOf_div hne h2

end CFSG.LeanEval.Ore.M
