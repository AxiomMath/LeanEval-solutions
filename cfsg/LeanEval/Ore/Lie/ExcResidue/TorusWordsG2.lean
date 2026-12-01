module

public import LeanEval.Ore.Lie.ExcResidue.TorusWords

/-!
# Level-flipping word for `G2`

Kernel-decided checks that the word `wordG2` flips the `routePNode` coordinate of every root (`hnode_G2`) and
reverses the `routePJ` path (`hw_G2`); companion of `TorusWords`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore.ExcSmall

theorem hnode_G2_fin : ∀ β ∈ rootFinset Tag.G2,
    (wordImage Tag.G2 wordG2 β) (routePNode Tag.G2) = -(β (routePNode Tag.G2)) := by
  decide +kernel

theorem hnode_G2 {β : Fin Tag.G2.rank → ℤ} (hβ : IsRoot Tag.G2 β) :
    (wordImage Tag.G2 wordG2 β) (routePNode Tag.G2) = -(β (routePNode Tag.G2)) :=
  hnode_G2_fin β (mem_rootFinset.2 hβ)

theorem hw_G2 : ∀ i k : Fin (1 + 1), i ≠ k →
    wordImage Tag.G2 wordG2 (pathRoot nodeG2 i k) = pathRoot nodeG2 (Fin.rev k) (Fin.rev i) := by
  decide +kernel

end CFSG.LeanEval.Ore.ExcResidue
