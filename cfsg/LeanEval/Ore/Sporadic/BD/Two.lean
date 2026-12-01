module

public import LeanEval.Ore.Sporadic.BD.Co2Bridge
public import LeanEval.Ore.Sporadic.BD.Defs
public import LeanEval.Ore.Sporadic.B.Wire
public import LeanEval.Ore.Sporadic.B.ExtraDAll
public import LeanEval.Ore.Sporadic.Local.CoverPrio3
public import LeanEval.Ore.Sporadic.Local.BA.ZB

/-!
# Baby Monster B-D: every 2-element is a commutator (`h2_elements`)

`Extra.B_two_elements_final` (B piece A, `B/Wire.lean`) with its bridge `hrep` discharged by
`co2Rep_eq_evalWord` (`Co2Bridge.lean`).  Open inputs: only the `Co2` export statements
(`Co2/Export.lean`, branch `s-Co2`).
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.BD

open CFSG.Blueprint CFSG.Blueprint.NativeSporadic CFSG.LeanEval.Ore.Co2M

/-- The `i`th Co2 class representative equals the evaluation of the translated representative word. -/
theorem hrep (i : Fin 60) :
    co2Rep i = Sporadic.Local.BA.evalWord (Sporadic.B.Extra.translate (co2RepWord i)) :=
  co2Rep_eq_evalWord i

/-- **B-A, assembled.** Every 2-element of `H₂` is a commutator of `B`. -/
theorem h2_elements : ∀ g ∈ H2, (∃ k, orderOf g = 2 ^ k) → g ∈ commutatorSet B := by
  intro g _ ⟨k, hk⟩
  exact Sporadic.B.Extra.B_two_elements_final hrep g ⟨k, hk ▸ pow_orderOf_eq_one g⟩

/-- E1 for the B-3B data: anything commuting with a conjugate of `zB` is a commutator -/
theorem hE1_zB : ∀ g j : B, IsConj j Sporadic.Local.BA.zB → Commute g j → g ∈ commutatorSet B := by
  intro g j hj hgj
  obtain ⟨c, hc⟩ := isConj_iff.1 hj
  have hmem : c * g * c⁻¹ ∈ CFSG.Monster.B.KB := by
    rw [← Sporadic.Local.BA.centralizer_zB, Subgroup.mem_centralizer_singleton_iff, ← hc]
    calc c * g * c⁻¹ * (c * j * c⁻¹) = c * (g * j) * c⁻¹ := by group
      _ = c * (j * g) * c⁻¹ := by rw [hgj.eq]
      _ = c * j * c⁻¹ * (c * g * c⁻¹) := by group
  have h := Sporadic.B.Extra.hKB_all hrep ⟨_, hmem⟩
  exact mem_commutatorSet_of_conj' (c := c) h

end CFSG.LeanEval.Ore.BD
