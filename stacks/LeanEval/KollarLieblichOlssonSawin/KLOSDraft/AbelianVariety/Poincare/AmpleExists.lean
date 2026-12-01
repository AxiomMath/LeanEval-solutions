module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.Defs
public import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.AbelianVarietyProjective
public import StacksFrontier.AlgebraicGeometry.AmpleBridge.Basic
public import StacksFrontier.AlgebraicGeometry.AmplePullback.Basic

set_option maxSynthPendingDepth 3

/-!
# An abelian variety carries an ample line bundle

Projectivity (Stacks Tag 0BFA) gives, through
`AlgebraicGeometry.isProjective_tfae_seven_of_exists_isAmple` (clause (5) of Tag 0B45), an
invertible module that is ample in the sense of `Stacks.Ample.IsAmple`; the bridge
`Stacks.AmpleBridge.isAmple_iff_isAmple` transports it to `Scheme.Modules.IsAmple`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.AV

variable {L : Type u} [Field L]

theorem exists_isAmple_aux (A : Ob L) [GrpObj A] [IsAbelianVariety L A] :
    ∃ N : LineBundle A, N.IsAmple := by
  have hproj := isProjective_of_isAbelianVariety L A
  have h := (isProjective_tfae_seven_of_exists_isAmple A.hom
    (Stacks.HProjective.exists_isAmple_of_isAffine (Spec (.of L)))).out 1 5
  obtain ⟨-, M, hM, hamp⟩ := h.mp hproj
  refine ⟨⟨M, hM⟩, ?_⟩
  letI : Stacks.Ample.IsInvertibleModule A.left M := hM
  exact (Stacks.AmpleBridge.isAmple_iff_isAmple A.left M).mp hamp

/-- The pullback of an ample line bundle along a closed immersion is ample (Stacks Tag 01PU). -/
theorem LineBundle.isAmple_pullback_of_isClosedImmersion {A B : Ob L} (φ : B ⟶ A)
    [IsClosedImmersion φ.left] (N : LineBundle A) (hN : N.IsAmple) :
    (N.pullback φ).IsAmple := by
  letI : Stacks.Ample.IsInvertibleModule A.left N.M := N.inv
  have h1 : Stacks.Ample.IsAmple A.left N.M :=
    (Stacks.AmpleBridge.isAmple_iff_isAmple A.left N.M).mpr hN
  have h2 := Stacks.AmplePullback.isAmple_modulePullback_of_isClosedImmersion φ.left N.M h1
  letI : Stacks.Ample.IsInvertibleModule B.left (N.pullback φ).M := (N.pullback φ).inv
  exact (Stacks.AmpleBridge.isAmple_iff_isAmple B.left (N.pullback φ).M).mp h2

end KLOS.AV

end
