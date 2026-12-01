module

public import LeanEval.Ore.Lie.ExcResidue.TorusWords

/-!
# Level-flipping words for `E7` and `E8`

Kernel-decided checks (`hnode_E7`, `hnode_E8`, `hw_E7`, `hw_E8`) that the word `w₀ · w₀^J` flips the
`routePNode` coordinate of every root and reverses the `routePJ` path; companion of `TorusWords`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore.ExcSmall

theorem hnode_E7_fin : ∀ β ∈ rootFinset Tag.E7,
    (wordImage Tag.E7 wordE7 β) (routePNode Tag.E7) = -(β (routePNode Tag.E7)) := by
  decide +kernel

theorem hnode_E7 {β : Fin Tag.E7.rank → ℤ} (hβ : IsRoot Tag.E7 β) :
    (wordImage Tag.E7 wordE7 β) (routePNode Tag.E7) = -(β (routePNode Tag.E7)) :=
  hnode_E7_fin β (mem_rootFinset.2 hβ)

theorem hw_E7 : ∀ i k : Fin (6 + 1), i ≠ k →
    wordImage Tag.E7 wordE7 (pathRoot nodeE7 i k) = pathRoot nodeE7 (Fin.rev k) (Fin.rev i) := by
  decide +kernel

theorem hnode_E8_fin : ∀ β ∈ rootFinset Tag.E8,
    (wordImage Tag.E8 wordE8 β) (routePNode Tag.E8) = -(β (routePNode Tag.E8)) := by
  decide +kernel

theorem hnode_E8 {β : Fin Tag.E8.rank → ℤ} (hβ : IsRoot Tag.E8 β) :
    (wordImage Tag.E8 wordE8 β) (routePNode Tag.E8) = -(β (routePNode Tag.E8)) :=
  hnode_E8_fin β (mem_rootFinset.2 hβ)

theorem hw_E8 : ∀ i k : Fin (7 + 1), i ≠ k →
    wordImage Tag.E8 wordE8 (pathRoot nodeE8 i k) = pathRoot nodeE8 (Fin.rev k) (Fin.rev i) := by
  decide +kernel

end CFSG.LeanEval.Ore.ExcResidue
