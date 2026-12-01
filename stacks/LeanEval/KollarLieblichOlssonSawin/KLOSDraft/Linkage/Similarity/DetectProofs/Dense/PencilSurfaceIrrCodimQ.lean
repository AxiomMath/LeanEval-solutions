module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilSurfaceIrrDefs

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The predicate `ReducibleCodimQ`: codimension `≥ 2` of the geometrically reducible locus

(Split out of `PencilSurfaceIrrCodimA2.lean` so that the Ji route `PencilSurfaceIrrCodimJi.lean` does
not depend on the Hodge-index route.)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace KLOS.Lsim.Dense


variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X] {Zs : Scheme.{u}} [IsIntegral Zs] [IsLocallyNoetherian Zs]
  (ι : Zs ⟶ X) [IsClosedImmersion ι]
  (A : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A]

/-- In every coordinate system on `Γ(Zs, ι^* A^{m₁})`, the geometrically reducible locus in
`k̄^r` has dimension `≤ r − 2`. -/
def ReducibleCodimQ (m₁ : ℕ) : Prop :=
  letI := kModule (ι ≫ f) (resMod ι A m₁)
  ∀ (r : ℕ) (b : Module.Basis (Fin r) k Γ(resMod ι A m₁, ⊤)),
    CodimGE2 (bcRed (ι ≫ f) (AlgebraicClosure k) (resMod ι A m₁) (fun i => b i))

/-- The least `M` such that all `m₁ ≥ M` satisfy `ReducibleCodimQ` (`0` if there is none). -/
def reducibleThreshold : ℕ :=
  sInf {M | ∀ m₁, M ≤ m₁ → ReducibleCodimQ (f := f) ι A m₁}

end KLOS.Lsim.Dense

end
