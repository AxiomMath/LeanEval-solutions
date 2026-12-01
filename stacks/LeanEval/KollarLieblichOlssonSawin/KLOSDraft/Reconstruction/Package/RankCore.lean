module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.SheafBridge
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.Dimension
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Dimension.OverField

set_option maxSynthPendingDepth 3

/-!
# `h⁰ ≥ 3` for very ample divisors in dimension `≥ 2`

`1, x₁/x₀, x₂/x₀` are `κ`-linearly independent sections: the coordinate functions of the immersion
`X → ℙᴺ_κ` generate `K(X)` of transcendence degree `dim X ≥ 2` (`topologicalKrullDim_eq_trdeg`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry KLOS.LeanEvalDefs

universe u

namespace KLOS

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
variable {κ : Type u} [Field κ] [Algebra κ X.functionField] {S : KStr X κ} {E : Div X}

theorem VeryAmpleModel.three_le_finrank (hdim : 2 ≤ topologicalKrullDim X)
    (Mo : VeryAmpleModel S E) : 3 ≤ Module.finrank κ (L κ E) := by
  haveI := Mo.immersion
  set ν := Stacks.ProjectiveFromSections.toProjectiveSpaceOver (fun i => Mo.e (Mo.b i))
    Mo.generates S.g with hν
  have hemb : Topology.IsEmbedding ν := ν.isEmbedding
  have h1 : topologicalKrullDim X ≤ topologicalKrullDim (projectiveSpaceOverRing Mo.N (.of κ)) := by
    rw [IsHomeomorph.topologicalKrullDim_eq _ (hemb.toHomeomorph.isHomeomorph)]
    exact topologicalKrullDim_subspace_le _ _
  rw [topologicalKrullDim_projectiveSpaceOverRing] at h1
  have h2 : 2 ≤ Mo.N := by
    have := hdim.trans h1
    exact_mod_cast this
  have h3 : Module.finrank κ (L κ E) = Mo.N + 1 := by
    rw [Module.finrank_eq_card_basis Mo.b]; simp
  omega

end KLOS

end
