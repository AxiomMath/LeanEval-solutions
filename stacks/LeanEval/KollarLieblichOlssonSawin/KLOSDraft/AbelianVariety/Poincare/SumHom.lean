module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Isogeny

set_option maxSynthPendingDepth 3

/-!
# The sum homomorphism `B ⊗ B' ⟶ A` (split out of `Poincare.lean` to avoid import cycles)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry MonObj

universe u

namespace KLOS.AV

variable {L : Type u} [Field L]

/-- The sum homomorphism `B ⊗ B' ⟶ A`, `(b, b') ↦ i b + j b'`, for homomorphisms `i : B ⟶ A`,
`j : B' ⟶ A` into a commutative group object. -/
def sumHom_poincare {A B B' : Ob L} [GrpObj A] [IsCommMonObj A] (i : B ⟶ A) (j : B' ⟶ A) : B ⊗ B' ⟶ A :=
  CartesianMonoidalCategory.fst B B' ≫ i * CartesianMonoidalCategory.snd B B' ≫ j

end KLOS.AV

end
