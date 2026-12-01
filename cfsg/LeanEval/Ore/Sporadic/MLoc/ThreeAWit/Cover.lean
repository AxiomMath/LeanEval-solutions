module

public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.Final
public import LeanEval.Ore.Sporadic.Fi24D.Export

/-!
# The class cover for `local3A_gmat'` from `Fi24D.rep_cover_isConj`

`local3A_hcov`: the cover hypothesis `hcov` of `local3A_gmat'` with `ι = Fin 108`, `rep = Fi24D.rep`.
`local3A_of_data`: `M_local_3A` from per-class lift data only.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster CFSG.Monster.Existence CFSG.Monster.Generated CFSG.Monster.Griess CFSG.YGroups
  CFSG.HardMathSupport.Dickson.I271 CFSG.HardMathSupport.Dickson.I271.TabMThreeA

/-- The class cover `hcov` of `local3A_gmat'` by the 108 representatives of `Fi24'`. -/
theorem local3A_hcov :
    ∀ g ∈ Subgroup.centralizer
          ({zetaM CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess} : Set MGriess),
        zetaM CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess ∈ Subgroup.zpowers g →
        NoInvolComm g → ∃ i : Fin 108, ∃ x : ↥(yMc CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess).range,
          (x : MGriess) = g ∧ IsConj (CFSG.LeanEval.Ore.Fi24D.rep i)
            (coverHom (yMc CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess) yJ
            (ker_yMc_le CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess) x) := by
  intro g hg _ _
  have hc := centralizer_zetaM_eq_range tabBThreeACard_thm
    CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess
  have hx : g ∈ (yMc CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess).range := by
    rw [← hc]; exact hg
  obtain ⟨i, hi⟩ := CFSG.LeanEval.Ore.Fi24D.rep_cover_isConj
    (coverHom (yMc CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess) yJ
      (ker_yMc_le CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess) ⟨g, hx⟩)
  exact ⟨i, ⟨g, hx⟩, rfl, hi⟩

/-- **`M_local_3A` from per-class lift data** (the class cover is supplied by `Fi24D`). -/
theorem local3A_of_data (m : Fin 108 → ℕ)
    (hdata : ∀ i : Fin 108,
      (∀ a : ℕ, (a = 1 ∨ a = 2) → Nonempty (LiftData CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess
        NoInvolComm (CFSG.LeanEval.Ore.Fi24D.rep i) (m i) a)) ∨
      Nonempty (LiftDataCoset CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess NoInvolComm
        (CFSG.LeanEval.Ore.Fi24D.rep i))) :
    ∀ g ∈ Subgroup.centralizer ({t3A} : Set Gmat), t3A ∈ Subgroup.zpowers g →
      NoInvol g → g ∈ commutatorSet Gmat :=
  local3A_gmat' CFSG.LeanEval.Ore.Fi24D.rep m local3A_hcov hdata

end CFSG.LeanEval.Ore.M
