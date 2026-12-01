module

public import LeanEval.Ore.Sporadic.MLoc.ThreeCUnique
public import LeanEval.Ore.Sporadic.MLoc.CoverInv
public import CFSG.HardMathSupport.Dickson.I271.SporGenR3Aux.TabMThreeAMain
public import CFSG.HardMathSupport.Dickson.I271.SporGenR3Aux.TabBThreeAGlue
public import CFSG.YGroups.Y443.Tri.AssemblyLit
public import CFSG.Monster.Existence.InvolutionClasses
public import LeanEval.Ore.Sporadic.MLoc.Exist

/-!
# `t3A` is conjugate to `eG ζ`

`isConj_eG_zetaM : IsConj (eG ζ) t3A` (the picked 3A element is the Monster element `ζ` of the
`3.Fi24'` cover, up to conjugacy), and the transfer `gmat_of_griess_3A` of a statement about
`C_{MGriess}(ζ)` to `C_{Gmat}(t3A)`.  Both elements are inverted by a 2A involution with
`c 3`-shape `Fi23` (the Norton class `c 3`); `c 4` would give `Th ≅ Fi23`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.Uniq

open CFSG.Monster.Generated CFSG.Monster.Existence CFSG.Open CFSG.Blueprint CFSG.Monster.GMS
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance

open CFSG.HardMathSupport.Dickson.I271 in
/-- **`ζ` lies in the class `c 3`, and so does every `Is3A` element** (hence they are conjugate). -/
theorem isConj_zeta_of_Is3A {x : Gmat} (hx : Is3A x) :
    IsConj (eG (TabMThreeA.zetaM CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess)) x := by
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
  obtain ⟨hx3, α, hα2, hcard, hinv, ⟨eF⟩⟩ := hx
  obtain ⟨h1, h2, h3⟩ := transport_inv hα2 hcard hinv
  have hy1 : (eG.symm x) ^ (2 * 1 + 1) = 1 := by
    rw [← map_pow, show 2 * 1 + 1 = orderOf x by rw [hx3], pow_orderOf_eq_one, map_one]
  obtain ⟨i, hi, hsh⟩ := hc _ (eG.symm x) 1 h1 h2 h3 hy1
  have ho := orderOf_eq_of_conj' hi
  rw [MulEquiv.orderOf_eq, hx3, hord i] at ho
  have h34 : i = 3 ∨ i = 4 := by
    revert ho
    fin_cases i <;> simp [suborbitClassOrder]
  rcases h34 with rfl | rfl
  · obtain ⟨d, hd⟩ := isConj_iff.1 (hi0.trans hi.symm)
    have := congrArg eG hd
    simp only [map_mul, map_inv, MulEquiv.apply_symm_apply] at this
    exact isConj_iff.2 ⟨eG d, by simpa [hζ] using this⟩
  · exfalso
    obtain ⟨eT⟩ : Nonempty (↥(cent2 (eG.symm α) (eG.symm α * eG.symm x)) ≃*
        NativeSporadic.Th) := hsh
    have hc1 := Nat.card_congr eT.toEquiv
    rw [cent2_eq, card_inf_cent_eG, Nat.card_congr eF.toEquiv,
      CFSG.ComponentClassification.UnbalancedCorr.card_nativeTh,
      CFSG.Sporadic.Fi23.card_Fi23] at hc1
    norm_num at hc1

end CFSG.LeanEval.Ore.M.Uniq

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.Monster.Existence CFSG.Monster.Griess CFSG.HardMathSupport.Dickson.I271

/-- the picked `t3A` is conjugate to `eG ζ` -/
theorem isConj_eG_zetaM :
    IsConj (eG (TabMThreeA.zetaM CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess)) t3A :=
  Uniq.isConj_zeta_of_Is3A (pick_spec M_ex3A_proof)

/-- Transfer from `C_{MGriess}(ζ)` to `C_{Gmat}(t3A)`, for a conjugation-invariant condition `Q`. -/
theorem gmat_of_griess_3A_pred (Q : Gmat → Prop) (hQ : ∀ (c g : Gmat), Q g → Q (c * g * c⁻¹))
    (P : ∀ g ∈ Subgroup.centralizer
          ({TabMThreeA.zetaM CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess} : Set MGriess),
        TabMThreeA.zetaM CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess ∈ Subgroup.zpowers g →
        Q (eG g) → g ∈ commutatorSet MGriess) :
    ∀ g ∈ Subgroup.centralizer ({t3A} : Set Gmat), t3A ∈ Subgroup.zpowers g →
      Q g → g ∈ commutatorSet Gmat := by
  intro g hg hroot hn
  obtain ⟨c, hc⟩ := isConj_iff.1 isConj_eG_zetaM
  set z := eG (TabMThreeA.zetaM CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess) with hzdef
  rw [Subgroup.mem_centralizer_singleton_iff] at hg
  have h1 := P (eG.symm (c⁻¹ * g * c)) ?_ ?_ ?_
  · obtain ⟨a, b, hab⟩ := mem_commutatorSet_iff.1 h1
    have : c⁻¹ * g * c ∈ commutatorSet Gmat := by
      refine mem_commutatorSet_iff.2 ⟨eG a, eG b, ?_⟩
      rw [← map_commutatorElement, hab]; simp
    exact mem_commutatorSet_of_conj c⁻¹ (by simpa using this)
  · rw [Subgroup.mem_centralizer_singleton_iff]
    apply eG.injective
    simp only [map_mul, MulEquiv.apply_symm_apply]
    change c⁻¹ * g * c * z = z * (c⁻¹ * g * c)
    have hg' : g * (c * z * c⁻¹) = (c * z * c⁻¹) * g := by rw [hc]; exact hg
    calc c⁻¹ * g * c * z = c⁻¹ * (g * (c * z * c⁻¹)) * c := by group
      _ = c⁻¹ * ((c * z * c⁻¹) * g) * c := by rw [hg']
      _ = z * (c⁻¹ * g * c) := by group
  · obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hroot
    refine Subgroup.mem_zpowers_iff.2 ⟨k, ?_⟩
    apply eG.injective
    rw [map_zpow]
    simp only [MulEquiv.apply_symm_apply]
    have hz : z = c⁻¹ * t3A * c := by rw [← hc]; group
    change (c⁻¹ * g * c) ^ k = z
    rw [hz, ← hk]
    have := conj_zpow (a := c⁻¹) (b := g) (i := k)
    simpa using this
  · simpa using hQ c⁻¹ g hn

/-- Transfer from `C_{MGriess}(ζ)` to `C_{Gmat}(t3A)` for elements with no commuting involution. -/
theorem gmat_of_griess_3A
    (P : ∀ g ∈ Subgroup.centralizer
          ({TabMThreeA.zetaM CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess} : Set MGriess),
        TabMThreeA.zetaM CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess ∈ Subgroup.zpowers g →
        NoInvolComm g → g ∈ commutatorSet MGriess) :
    ∀ g ∈ Subgroup.centralizer ({t3A} : Set Gmat), t3A ∈ Subgroup.zpowers g →
      NoInvol g → g ∈ commutatorSet Gmat := by
  refine gmat_of_griess_3A_pred NoInvol (fun c g hg w hw hc => ?_) (fun g hg hr hn => P g hg hr ?_)
  · refine hg (c⁻¹ * w * c) ?_ ?_
    · rw [← hw]
      simpa using MulEquiv.orderOf_eq (MulAut.conj c⁻¹) w
    · have := congrArg (fun y => c⁻¹ * y * c) hc
      simpa [mul_assoc] using this
  · intro w hw2 hwc
    exact hn (eG w) (by rw [MulEquiv.orderOf_eq]; exact hw2) (by
      have := congrArg eG hwc
      simpa [map_mul] using this)

end CFSG.LeanEval.Ore.M
