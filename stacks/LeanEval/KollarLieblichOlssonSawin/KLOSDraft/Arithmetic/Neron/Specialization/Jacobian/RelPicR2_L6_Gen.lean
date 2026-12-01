module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicR2_L5Ring
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicR2_L6_Cls
public import StacksFrontier.RingTheory.Smooth.RegularRing

set_option maxSynthPendingDepth 3

/-!
# L6: `cls_eq_of_generic` (EXT-3), generic ⟹ everywhere over the cover
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial Stacks.SheafOfModules

universe u

namespace KLOS.Neron.Spec.R2.L6

open KLOS.MordellWeil.Weak.Spreading (restrictGrpObj restrictPts specAlg)

variable {k : Type u} [Field k] {U T : Scheme.{u}} {j : U ⟶ P1 k} {π : T ⟶ U}
  {f' : k[X]} {c' : Chart (j ≫ P1.toSpec k) f'}

/-- `k[X]_{f'}` is a regular ring. -/
theorem isRegularRing_away (f : k[X]) : IsRegularRing (Localization.Away f) := by
  haveI : IsRegularRing k[X] := inferInstance
  exact R2.isRegularRing_of_isLocalization k[X] (Submonoid.powers f) _

/-- The cover `B` is a regular ring (étale over the regular ring `A'_a`). -/
theorem cover_isRegularRing (cov : CoverData c' π) : IsRegularRing cov.B := by
  haveI : IsRegularRing (Localization.Away f') := isRegularRing_away f'
  haveI : IsRegularRing (Localization.Away cov.a) :=
    R2.isRegularRing_of_isLocalization (Localization.Away f') (Submonoid.powers cov.a) _
  haveI : Algebra.Smooth (Localization.Away cov.a) cov.B := inferInstance
  exact Algebra.isRegularRing_of_smooth (Localization.Away cov.a) cov.B

end KLOS.Neron.Spec.R2.L6

end
