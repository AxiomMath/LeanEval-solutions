module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelB2V2b
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelZero
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.GraphMain
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.RecogProofs.SectionOrd

set_option maxSynthPendingDepth 3

/-!
# The graph map `φ_U : U ⟶ ℙᵐ` and the homogeneous coordinates

`piota σ f : U ⟶ Proj k[x₀..x_m]` is `graphMap σ f` followed by the comparison isomorphism
`ℙᵐ_k ≅ Proj k[x]`.  We record (C1) the chart `D₊(x_j)` pulls back to the non-vanishing open of
`σ_j`, and (C2) the generic relation `σ_j = (x_j/x_a)(φ) · σ_a` in the generic stalk of `L`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Ji.V2

attribute [local instance] MvPolynomial.gradedAlgebra

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  {L : X.Modules} [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
  [Stacks.Ample.IsInvertibleModule X L] {m : ℕ} (σ : Fin (m + 1) → Γ(L, ⊤))

/-- The comparison isomorphism `ℙᵐ_k = Proj k[x] ≅` base-change model of projective space. -/
def pnE (k : Type u) [Field k] (m : ℕ) : Pn k m ≅ projectiveSpaceOver m (Spec (.of k)) :=
  asIso (Stacks.AlgebraicGeometry.ProjPolyChart.projCompare k m)

/-- The graph map `φ_U : U ⟶ Proj k[x₀..x_m]` (to the polynomial model). -/
def piota (f : X ⟶ Spec (.of k)) : (baseFreeOpen σ : Scheme.{u}) ⟶ Pn k m :=
  graphMap σ f ≫ (pnE k m).inv

end KLOS.Ji.V2

end
