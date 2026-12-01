module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Isogeny
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.SumHom
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.Complement
public import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.AbelianVariety

set_option maxSynthPendingDepth 3

/-!
# C1/C2: Poincaré reducibility (node AV-C, `blueprint/B-AV-poincare.md`)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry MonObj

universe u

namespace KLOS.AV

variable {L : Type u} [Field L]

/-- **C1 (Poincaré reducibility).** An abelian subvariety `i : B ⟶ A` of an abelian variety over an
algebraically closed field of characteristic `0` has a complementary abelian subvariety `j : B' ⟶ A`
with `B × B' ⟶ A` an isogeny. -/
theorem exists_complement [IsAlgClosed L] [CharZero L] (A B : Ob L) [GrpObj A] [IsCommMonObj A]
    [GrpObj B] [IsAbelianVariety L A] [IsAbelianVariety L B] (i : B ⟶ A) [IsMonHom i]
    (hi : IsClosedImmersion i.left) :
    ∃ (B' : Ob L) (_ : GrpObj B') (_ : IsAbelianVariety L B') (j : B' ⟶ A) (_ : IsMonHom j),
      IsClosedImmersion j.left ∧ IsIsogeny (sumHom_poincare i j) :=
  exists_complement_aux A B i hi

end KLOS.AV

end
