module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.GBaseNormal
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicR2Defs
public import StacksFrontier.RingTheory.Smooth.RegularRing

set_option maxSynthPendingDepth 3

/-!
# L6: the cover over a regular base is regular (generalised base)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.Neron.Spec.G.R2.L6

variable {k : Type u} [Field k] {U T : Scheme.{u}} {p : U ⟶ Spec (CommRingCat.of k)} {Ab : Type u}
  [CommRing Ab] [Algebra k Ab] [IsGBase k Ab] {c : Chart p Ab} {π : T ⟶ U}

/-- The cover `B` is a regular ring (étale over the regular ring `Ab_a`). -/
theorem cover_isRegularRing (cov : CoverData c π) : IsRegularRing cov.B := by
  haveI : IsRegularRing (Localization.Away cov.a) :=
    isRegularRing_of_isLocalization_g Ab (Submonoid.powers cov.a) _
  haveI : Algebra.Smooth (Localization.Away cov.a) cov.B := inferInstance
  exact Algebra.isRegularRing_of_smooth (Localization.Away cov.a) cov.B

end KLOS.Neron.Spec.G.R2.L6

end
