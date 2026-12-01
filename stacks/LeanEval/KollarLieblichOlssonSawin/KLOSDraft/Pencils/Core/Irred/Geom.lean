module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.IrredProofs.Model

set_option maxSynthPendingDepth 3

/-!
# Affine model for the generic-irreducibility argument (book 6.1.10)

Leaf (scheme theory): choose a nonempty affine open `U = Spec B ⊆ X` and a finitely generated
`k`-subalgebra `A ≤ B ∩ F` with `Frac A = F`. The codimension-one points outside `U` are
finitely many (`Z`), and each codimension-one `y ∈ U` is a height-one prime `Q y` of `B`, with
`𝒪_{X,y} = B_{Q y}` inside `K(X)`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.Irred

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {k : Type u} [Field k]
  {f : X ⟶ Spec (.of k)}

/-- **Leaf Irr-4 (affine model).** -/
theorem exists_affine_model (hX : NPVar X k f) [IsProper f] (F : PencilField f)
    (hF : F.IsPencil f) :
    letI := functionFieldAlgebra f
    ∃ (A B : Subalgebra k X.functionField) (hAB : A ≤ B), A.FG ∧ B.FG ∧
      A.toSubring ≤ F.toSubalgebra.toSubring ∧
      (∀ x ∈ F, ∃ a ∈ A, ∃ c ∈ A, c ≠ 0 ∧ x = a / c) ∧
      (∀ x : X.functionField, ∃ b ∈ B, ∃ c ∈ B, c ≠ 0 ∧ x = b / c) ∧
      ∃ Z : Set (CodimOne X), Z.Finite ∧ ∃ Q : CodimOne X → Ideal B, Set.InjOn Q Zᶜ ∧
        ∀ y ∉ Z, (Q y).IsPrime ∧ (Q y).height = 1 ∧
          ∀ x : X.functionField, x ∈ (algebraMap (X.presheaf.stalk y.1) X.functionField).range ↔
            ∃ b c : B, c ∉ Q y ∧ x * (c : X.functionField) = b :=
  exists_affine_model_aux hX F hF

end KLOS.Irred

end
