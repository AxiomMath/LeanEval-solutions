module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.SectionRingVeronese
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.SectionRingProj
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.SectionRingBridge.Finite

set_option maxSynthPendingDepth 3

/-!
# Finite generation of the section ring of an ample divisor (Serre; Stacks 0B5T, Hartshorne II.5)

For `X` projective over a field and `D` ample, `R(D) = ⊕_m L(mD) T^m` is a finitely generated
`κ`-algebra.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace KLOS

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
variable (κ : Type u) [Field κ] [Algebra κ X.functionField]

/-- Serre: the section ring of an ample divisor on a projective variety is finitely generated.
(`L(0) = κ` by `IsConstantField`.) -/
theorem exists_finite_generators (hX : GoodVariety X κ) {D : Div X} (hD : IsBasisAmple X D) :
    ∃ gens : Finset (ℕ × X.functionField), (∀ p ∈ gens, 0 < p.1 ∧ p.2 ∈ L κ (p.1 • D)) ∧
      IsGeneratedBy (fun m => L κ (m • D)) gens :=
  exists_finite_generators_bridge hX hD

end KLOS

end
