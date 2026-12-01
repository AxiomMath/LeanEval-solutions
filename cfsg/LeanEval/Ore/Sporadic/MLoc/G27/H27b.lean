module

public import LeanEval.Ore.Sporadic.MLoc.G27.Final
public import LeanEval.Ore.Sporadic.MLoc.G27.Id.Main
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterThreeBGmat

/-!
# H_27b

Every element of order 27 of `Gmat` is a commutator (no hypothesis on the centraliser is needed:
both order-27 classes of the Monster are real, and the inverting element is built inside
`N(⟨tbw⟩) = Q.2Suz.2`, see `tasks/spor-M-27b.md`).  The two Monster word identities are the kernel
certificate `G27.Id`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.G27

open CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF
open CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Monster.Generated

theorem base_gw : gw b1iW = tbb₁⁻¹ ∧ gw b2iW = tbb₂⁻¹ := by
  have hE : agreeAll m3bBaseEqs = true :=
    (agreeAll_append_iff.1 (m3bEqs_all : agreeAll (m3bBaseEqs ++ m3bClassEqs) = true)).1
  exact ⟨(base_facts hE).1, (base_facts hE).2.1⟩

theorem h27b : ∀ g : Gmat, orderOf g = 27 → g ∈ commutatorSet Gmat := by
  obtain ⟨h1, h2⟩ := base_gw
  have h := CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.G27.Id.g27id_eq
  exact h27b_of_identities h1 h2 (Subtype.ext h.1) (Subtype.ext h.2)

end CFSG.LeanEval.Ore.M.G27
