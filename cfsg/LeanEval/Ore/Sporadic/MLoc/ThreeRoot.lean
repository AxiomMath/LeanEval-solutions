module

public import LeanEval.Ore.Sporadic.MLoc.ThreeCUnique
public import LeanEval.Ore.Sporadic.MLoc.ThreeAConj
public import CFSG.HardMathSupport.Dickson.I271.SporGenR3Aux.TabMThreeAMain
public import CFSG.HardMathSupport.Dickson.I271.SporGenR3Aux.TabBThreeAGlue
public import CFSG.YGroups.Y443.Tri.AssemblyLit
public import CFSG.Monster.Existence.InvolutionClasses

/-!
# Order-3 elements inverted by a 2A involution are 3A or 3C

`inverted3_cases`: if `y` has order 3 and is inverted by a 2A involution, then `y ~ t3A` or `Is3C y`
(hence `y ~ t3C`).  Uses the Norton graph classes `c 3` (shape Fi23) and `c 4` (shape Th), and
`zetaM_spec` (`23 ∣ |C(t) ∩ C(ζ)|`, which rules out the Th shape for `t3A`).
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.Uniq

open CFSG.Monster.Generated CFSG.Monster.Existence CFSG.Open CFSG.Blueprint CFSG.Monster.GMS
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance

/-- transport of the two-point centraliser along `eG` as a `MulEquiv` -/
noncomputable def cent2Equiv (α x : Gmat) :
    ↥(Subgroup.centralizer ({α} : Set Gmat) ⊓ Subgroup.centralizer ({x} : Set Gmat)) ≃*
      ↥(cent (eG.symm α) ⊓ cent (eG.symm x)) where
  toFun g := ⟨eG.symm g.1, by
    have h1 : α * g.1 = g.1 * α := Subgroup.mem_centralizer_iff.mp g.2.1 α (Set.mem_singleton _)
    have h2 : x * g.1 = g.1 * x := Subgroup.mem_centralizer_iff.mp g.2.2 x (Set.mem_singleton _)
    refine ⟨Subgroup.mem_centralizer_iff.mpr (fun h hh => ?_),
      Subgroup.mem_centralizer_iff.mpr (fun h hh => ?_)⟩
    · rw [Set.mem_singleton_iff.mp hh, ← map_mul, ← map_mul, h1]
    · rw [Set.mem_singleton_iff.mp hh, ← map_mul, ← map_mul, h2]⟩
  invFun g := ⟨eG g.1, by
    have h1 : eG.symm α * g.1 = g.1 * eG.symm α :=
      Subgroup.mem_centralizer_iff.mp g.2.1 _ (Set.mem_singleton _)
    have h2 : eG.symm x * g.1 = g.1 * eG.symm x :=
      Subgroup.mem_centralizer_iff.mp g.2.2 _ (Set.mem_singleton _)
    refine ⟨Subgroup.mem_centralizer_iff.mpr (fun h hh => ?_),
      Subgroup.mem_centralizer_iff.mpr (fun h hh => ?_)⟩
    · rw [Set.mem_singleton_iff.mp hh]
      have := congrArg eG h1; simpa using this
    · rw [Set.mem_singleton_iff.mp hh]
      have := congrArg eG h2; simpa using this⟩
  left_inv g := Subtype.ext (by simp)
  right_inv g := Subtype.ext (by simp)
  map_mul' g h := Subtype.ext (by simp)

open CFSG.HardMathSupport.Dickson.I271 in
/-- **inverted order-3 elements are 3A or 3C** -/
theorem inverted3_cases {y : Gmat} (hy3 : orderOf y = 3) (hI : InvertedByTwoA y) :
    IsConj t3A y ∨ Is3C y := by
  obtain ⟨c, hinj, hord, hc⟩ := class_of_inverted
    (CFSG.Milestones.cl_lit_monster_existence_griess_conway)
  have hG := CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess
  obtain ⟨hζ3, hζinv, h23, -⟩ := TabMThreeA.zetaM_spec tabBThreeACard_thm hG
  set ζ := TabMThreeA.zetaM hG with hζ
  have hA : IsTwoACentralizer tGriess :=
    (CFSG.YGroups.Y443.monster_clauses_MGriess).2.2
  have hcentT : Nat.card ↥(cent tGriess) = twoBabyOrder :=
    natCard_cent_tGriess_of hA
  have h17 : 17 ∣ Nat.card ↥(cent tGriess) := by rw [hcentT]; norm_num [twoBabyOrder]
  have hζ1 : ζ ^ (2 * 1 + 1) = 1 := by
    rw [show 2 * 1 + 1 = orderOf ζ by rw [hζ3], pow_orderOf_eq_one]
  obtain ⟨i0, hi0, hsh0⟩ := hc tGriess ζ 1 orderOf_tGriess h17 hζinv hζ1
  have ho0 := orderOf_eq_of_conj' hi0
  rw [hζ3, hord i0] at ho0
  have hi0' : i0 = 3 := by
    have h34 : i0 = 3 ∨ i0 = 4 := by
      revert ho0
      fin_cases i0 <;> simp [suborbitClassOrder]
    rcases h34 with h | h
    · exact h
    · exfalso
      subst h
      obtain ⟨eT⟩ : Nonempty (↥(cent2 tGriess (tGriess * ζ)) ≃* NativeSporadic.Th) := hsh0
      have hc1 := Nat.card_congr eT.toEquiv
      rw [cent2_eq, CFSG.ComponentClassification.UnbalancedCorr.card_nativeTh] at hc1
      have h23' : 23 ∣ Nat.card ↥(cent tGriess ⊓ cent ζ) := h23
      rw [hc1] at h23'
      norm_num at h23'
  rw [hi0'] at hi0
  -- the element `y`
  obtain ⟨α, hα2, hcard, hinv⟩ := hI
  obtain ⟨h1, h2, h3⟩ := transport_inv hα2 hcard hinv
  have hy1 : (eG.symm y) ^ (2 * 1 + 1) = 1 := by
    rw [← map_pow, show 2 * 1 + 1 = orderOf y by rw [hy3], pow_orderOf_eq_one, map_one]
  obtain ⟨i, hi, hsh⟩ := hc _ (eG.symm y) 1 h1 h2 h3 hy1
  have ho := orderOf_eq_of_conj' hi
  rw [MulEquiv.orderOf_eq, hy3, hord i] at ho
  have h34 : i = 3 ∨ i = 4 := by
    revert ho
    fin_cases i <;> simp [suborbitClassOrder]
  rcases h34 with rfl | rfl
  · left
    obtain ⟨d, hd⟩ := isConj_iff.1 (hi0.trans hi.symm)
    have := congrArg eG hd
    simp only [map_mul, map_inv, MulEquiv.apply_symm_apply] at this
    exact (isConj_eG_zetaM.symm).trans (isConj_iff.2 ⟨eG d, this⟩)
  · right
    obtain ⟨eF⟩ : Nonempty (↥(cent2 (eG.symm α) (eG.symm α * eG.symm y)) ≃*
        NativeSporadic.Th) := hsh
    refine ⟨hy3, α, hα2, hcard, hinv, ⟨(cent2Equiv α y).trans
      ((MulEquiv.subgroupCongr (cent2_eq (eG.symm α) (eG.symm y)).symm).trans eF)⟩⟩

end CFSG.LeanEval.Ore.M.Uniq
