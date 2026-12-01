module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.Main
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.Projective
public import StacksFrontier.AlgebraicGeometry.Quot.ProjectivePairProductEmbedding
public import StacksFrontier.AlgebraicGeometry.AmplePullback.Affine
public import StacksFrontier.AlgebraicGeometry.AmpleBridge.Basic
public import StacksFrontier.AlgebraicGeometry.AmpleTransport.Basic
public import StacksFrontier.AlgebraicGeometry.Variety.SeparatingPointsTangentVectors.Canonical

set_option maxSynthPendingDepth 3

/-!
# A very ample invertible module is ample
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Stacks.Ample

universe u

namespace KLOS.Ji

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  {L₀ : X.Modules} [IsInvertibleModule X L₀]

/-- A very ample invertible module (closed immersion into `ℙᴺ_k` given by finitely many
generating sections) is ample: `L₀` is the pullback of `𝒪(1)` (ample on `ℙᴺ_k`) along the closed
immersion. -/
theorem isAmple_of_isVeryAmpleModule (hL₀ : IsVeryAmpleModule f L₀) :
    Scheme.Modules.IsAmple X L₀ := by
  obtain ⟨N, s, hs, hci⟩ := hL₀
  obtain ⟨θ, -⟩ := AlgebraicGeometry.exists_iso_projectiveSpaceTwistingSheaf_toProjectiveSpaceOver
    s hs f
  have hP : Scheme.Modules.IsAmple (projectiveSpaceOver N (Spec (.of k)))
      (Stacks.AmpleProjectiveImmersion.projectiveSpaceTwistingSheaf N (Spec (.of k))) :=
    (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple _ _).mpr
      (Stacks.ProjectiveSpace.isAmple_projectiveSpaceTwistingSheaf (n := N) (S := Spec (.of k)))
  have h1 := Scheme.Modules.isAmple_pullback_of_isClosedImmersion
    (Stacks.ProjectiveFromSections.toProjectiveSpaceOver s hs f) _ hP
  exact Scheme.Modules.isAmple_of_iso θ h1

end KLOS.Ji

end
