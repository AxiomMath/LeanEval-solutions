module

public import LeanEval.Ore.Sporadic.MLoc.Glue
public import LeanEval.Ore.Sporadic.MLoc.CoverInv
public import LeanEval.Ore.Sporadic.MLoc.LiftInvol
public import LeanEval.Ore.Sporadic.MLoc.Exist
public import LeanEval.Ore.Sporadic.MLoc.ThreeAConj
public import LeanEval.Ore.Sporadic.MLoc.Defs
public import CFSG.HardMathSupport.Dickson.I271.SporGenR3Aux.TabMThreeAMain
public import CFSG.HardMathSupport.Dickson.I271.SporGenR3Aux.TabBThreeAGlue
public import CFSG.Milestones.CL_LIT_Monster_existence_Griess_Conway

/-!
# `C(3A)` in the Griess model, reduced to Fi24′ class data

`C(ζ) = range (yMc)` with `θ = coverHom (yMc, yJ) : C(ζ) → J` onto, kernel `⟨ζ⟩` (corpus
`centralizer_zetaM_eq_range`, `ker_coverHom_yMc`). So `elem_mem_commutatorSet` reduces
"every element of `C(ζ)` is a commutator" to
* a class cover of `J` by reps `rep i`, and
* for each `i` a lift `y_i ∈ [Y442, Y442]` with `yJ y_i = rep i` such that `yMc y_i · ζ^k` is a
  commutator in the Monster for `k = 0, 1, 2` (all `k`).
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster CFSG.Monster.Existence CFSG.Monster.Generated CFSG.Monster.Griess CFSG.YGroups
  CFSG.HardMathSupport.Dickson.I271 CFSG.HardMathSupport.Dickson.I271.TabMThreeA

/-- `NoInvolComm` is conjugation invariant. -/
theorem noInvolComm_conj' {G : Type*} [Group G] {g : G} (x : G) (hg : NoInvolComm g) :
    NoInvolComm (x * g * x⁻¹) := by
  intro w hw hc
  refine hg (x⁻¹ * w * x) ?_ ?_
  · rw [← hw]
    simpa using MulEquiv.orderOf_eq (MulAut.conj x⁻¹) w
  · have := congrArg (fun y => x⁻¹ * y * x) hc
    simpa [mul_assoc] using this

theorem local3A_griess (hG : Gmat = AutO) {ι : Type*} (rep : ι → CFSG.Sporadic.Fi24.J)
    (hcov : ∀ j : CFSG.Sporadic.Fi24.J, (∀ u : CFSG.Sporadic.Fi24.J, orderOf u = 2 → u * j ≠ j * u) →
      ∃ i, IsConj (rep i) j)
    (hw : ∀ i, ∃ y : ↥(commutator (YGroup 4 4 2)), yJ y = rep i ∧
      ∀ k : ℕ, NoInvolComm (yMc hG y * zetaM hG ^ k) →
        yMc hG y * zetaM hG ^ k ∈ commutatorSet MGriess) :
    ∀ g ∈ Subgroup.centralizer ({zetaM hG} : Set MGriess), NoInvolComm g →
      g ∈ commutatorSet MGriess := by
  have hc := centralizer_zetaM_eq_range tabBThreeACard_thm hG
  have h := ker_yMc_le hG
  obtain ⟨hζ3, -, -, hker⟩ := ker_coverHom_yMc hG h
  haveI : Finite MGriess := CFSG.Milestones.cl_lit_monster_existence_griess_conway.1.1
  choose y hy1 hy2 using hw
  let c : ι → ↥(yMc hG).range := fun i => (yMc hG).rangeRestrict (y i)
  have hθc : ∀ i, coverHom (yMc hG) yJ h (c i) = rep i := fun i => by
    rw [coverHom_rangeRestrict]; exact hy1 i
  have hcentr : ∀ d : ↥(yMc hG).range, (d : MGriess) * zetaM hG = zetaM hG * (d : MGriess) := by
    intro d
    have : (d : MGriess) ∈ Subgroup.centralizer ({zetaM hG} : Set MGriess) := by
      rw [hc]; exact d.2
    exact Subgroup.mem_centralizer_singleton_iff.1 this
  have key := elem_mem_commutatorSet_pred (G := MGriess) (yMc hG).range
    (Subgroup.zpowers (zetaM hG)) (coverHom (yMc hG) yJ h)
    (coverHom_surjective h yJ_surjective) hker NoInvolComm
    (fun x g hg => noInvolComm_conj' x hg) c ?_ ?_
  · intro g hg hn
    rw [hc] at hg
    exact key ⟨g, hg⟩ hn
  · intro i v hv hn
    obtain ⟨k, rfl⟩ := (mem_powers_iff_mem_zpowers.2 hv : _ ∈ Submonoid.powers _)
    exact hy2 i k hn
  · intro x hn
    obtain ⟨i, hi⟩ := hcov (coverHom (yMc hG) yJ h x) (fun u hu hcomm => by
      obtain ⟨w, hw2, hwc⟩ := lift_involution (yMc hG).range (coverHom (yMc hG) yJ h)
        (coverHom_surjective h yJ_surjective) (zetaM hG) hζ3 hker hcentr x u hu hcomm
      exact hn w hw2 hwc)
    exact ⟨i, by rw [hθc]; exact hi⟩

/-- transported to `Gmat`: the 3A input of the cover (for `NoInvol` elements only) -/
theorem local3A_gmat {ι : Type*} (rep : ι → CFSG.Sporadic.Fi24.J)
    (hcov : ∀ j : CFSG.Sporadic.Fi24.J, (∀ u : CFSG.Sporadic.Fi24.J, orderOf u = 2 → u * j ≠ j * u) →
      ∃ i, IsConj (rep i) j)
    (hw : ∀ i, ∃ y : ↥(commutator (YGroup 4 4 2)),
      yJ y = rep i ∧ ∀ k : ℕ, NoInvolComm (yMc CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess y *
        zetaM CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess ^ k) →
          yMc CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess y *
        zetaM CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess ^ k ∈
          commutatorSet MGriess) :
    ∀ g ∈ Subgroup.centralizer ({t3A} : Set Gmat), t3A ∈ Subgroup.zpowers g →
      NoInvol g → g ∈ commutatorSet Gmat :=
  gmat_of_griess_3A (fun g hg _ hn' => local3A_griess
    CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess rep hcov hw g hg hn')

end CFSG.LeanEval.Ore.M
