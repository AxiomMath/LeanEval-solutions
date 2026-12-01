module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.CoreProof.Defs
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.ChowDegree
public import StacksFrontier.AlgebraicGeometry.ClosedSupportFiniteness.Basic

set_option maxSynthPendingDepth 3

/-!
# The degree of the zero-cycle of a zero-dimensional closed subscheme
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Stacks.Chow

universe u

namespace KLOS.CoreProof.ChowBridge

/-- `deg [D]_0 = dim_k Γ(D, 𝒪_D)` for a zero-dimensional closed subscheme `D` of a proper
`k`-scheme `Z`. -/
theorem chowDegree_cycle_eq_finrank (k : Type u) [Field k] {Z : Scheme.{u}}
    (g : Z ⟶ Spec (.of k)) [IsProper g] (D : Z.IdealSheafData)
    (h0 : topologicalKrullDim D.subscheme ≤ 0) :
    chowDegree (fieldChowSituation k) (fieldChowSituation_dimensionFunction_eq_zero k) g
        (IsLocalRing.closedPoint k)
        (QuotientAddGroup.mk' (rationalEquivalences (fieldChowSituation k) g 0)
          (cycleAssociatedToClosedSubscheme (fieldChowSituation k) g D.subschemeι 0)) =
      letI := idealSubschemeAlgebra g D
      (Module.finrank k Γ(D.subscheme, ⊤) : ℤ) := by
  have : IsFinite (D.subschemeι ≫ g) :=
    isFinite_of_isProper_of_topologicalKrullDim_le_zero (D.subschemeι ≫ g) h0
  refine (chowDegree_mk (fieldChowSituation k) _ g _ _).trans ?_
  exact cycleDegree_cycleAssociatedToClosedSubscheme_eq_finrank_globalSections k g D
    (schemeDeltaDimension_fieldChowSituation_le_of_topologicalKrullDim_le k g D.subschemeι 0 h0) _

end KLOS.CoreProof.ChowBridge

end
