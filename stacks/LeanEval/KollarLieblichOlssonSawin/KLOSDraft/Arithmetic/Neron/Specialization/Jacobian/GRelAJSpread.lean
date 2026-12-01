module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicAssembly

set_option maxSynthPendingDepth 3

/-!
# `exists_modelAJ` (E1) (port of `Jacobian/RelAJSpread.lean`)

Proved from the route-R2 leaves of `RelPicAssembly` (currently the placeholder in `GPending.lean`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial Stacks.SheafOfModules

open KLOS.Descent.Lnt (GSetting)

universe u

namespace KLOS.Neron.Spec.G

variable {k : Type u} [Field k] {U T : Scheme.{u}} {Cb : Scheme.{u}} {cb : Cb ⟶ Spec (CommRingCat.of k)}
  {j : U ⟶ Cb} {π : T ⟶ U}

/-- **(E1) The relative Picard scheme on field points, with algebraicity**, from route R2. -/
theorem exists_modelAJ [CharZero k] (h : GSetting k Cb U T cb j π) {Ab : Type u} [CommRing Ab]
    [Algebra k Ab] [IsGBase k Ab] (c : Chart (j ≫ cb) Ab) :
    ∃ (Ab' : Type u) (_ : CommRing Ab') (_ : Algebra k Ab') (_ : IsGBase k Ab')
      (c' : Chart (j ≫ cb) Ab') (J : Over (Spec (CommRingCat.of Ab'))) (_ : GrpObj J)
      (_ : IsCommMonObj J) (_ : IsAbelianScheme J), Nonempty (ModelAJ c' π J) :=
  R2.exists_modelAJ_R2 h c

end KLOS.Neron.Spec.G

end
