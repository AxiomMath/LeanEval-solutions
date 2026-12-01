module

public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.CoreCoset

/-!
# `M_local_3A` from per-class lift data (rooted or coset form)

`local3A_gmat'`: the Gmat form of `local3A_core'`, with the statement of `Inputs.M_local_3A`, from a class cover `hcov`
and lift data `hdata` for the Fi24′ classes `rep i`.  The cover and the lift data are the hypotheses the other
development files supply.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster CFSG.Monster.Existence CFSG.Monster.Generated CFSG.Monster.Griess CFSG.YGroups
  CFSG.HardMathSupport.Dickson.I271 CFSG.HardMathSupport.Dickson.I271.TabMThreeA

theorem local3A_gmat' {ι : Type*} (rep : ι → CFSG.Sporadic.Fi24.J) (m : ι → ℕ)
    (hcov : ∀ g ∈ Subgroup.centralizer
          ({zetaM CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess} : Set MGriess),
        zetaM CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess ∈ Subgroup.zpowers g →
        NoInvolComm g → ∃ i, ∃ x : ↥(yMc CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess).range,
          (x : MGriess) = g ∧ IsConj (rep i) (coverHom (yMc CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess) yJ
            (ker_yMc_le CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess) x))
    (hdata : ∀ i,
      (∀ a : ℕ, (a = 1 ∨ a = 2) → Nonempty (LiftData CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess
        NoInvolComm (rep i) (m i) a)) ∨
      Nonempty (LiftDataCoset CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess NoInvolComm (rep i))) :
    ∀ g ∈ Subgroup.centralizer ({t3A} : Set Gmat), t3A ∈ Subgroup.zpowers g →
      NoInvol g → g ∈ commutatorSet Gmat := by
  refine gmat_of_griess_3A (fun g hg hroot hn => ?_)
  exact local3A_core' CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess rep m NoInvolComm
    (fun x g hg => noInvolComm_conj' x hg) hcov hdata g hg hroot hn

end CFSG.LeanEval.Ore.M
