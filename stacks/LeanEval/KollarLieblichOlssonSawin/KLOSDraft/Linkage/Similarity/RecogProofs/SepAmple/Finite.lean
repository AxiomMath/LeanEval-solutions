module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.RecogProofs.SepAmple.BaseFree
public import StacksFrontier.AlgebraicGeometry.AmpleFiniteSurjective.Basic
public import StacksFrontier.AlgebraicGeometry.AmpleTransport.Basic
public import StacksFrontier.AlgebraicGeometry.ProjectiveFromSections.PinnedTwist
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.AmpleTwistingSheaf

set_option maxSynthPendingDepth 3

/-!
# A quasi-finite map to projective space pulls back an ample sheaf (helpers)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Stacks.Ample Stacks.AmpleProjectiveImmersion

universe u

namespace KLOS.Lsim

variable {X : Scheme.{u}} {k : Type u} [Field k]

/-- A proper locally quasi-finite morphism to `ℙʳ_k` pulls back `𝒪(1)` to an ample sheaf. -/
theorem isAmple_of_quasiFinite {r : ℕ} (f : X ⟶ Spec (.of k)) [IsProper f]
    (p : X ⟶ projectiveSpaceOver r (Spec (.of k)))
    (hp : p ≫ (projectiveSpaceOver r (Spec (.of k)) ↘ Spec (.of k)) = f)
    (M : X.Modules) [IsInvertibleModule X M]
    (e : (Scheme.Modules.pullback p).obj (projectiveSpaceTwistingSheaf r (Spec (.of k))) ≅ M)
    (hqf : LocallyQuasiFinite p) : Scheme.Modules.IsAmple X M := by
  haveI : IsProper (p ≫ (projectiveSpaceOver r (Spec (.of k)) ↘ Spec (.of k))) := by
    rw [hp]; infer_instance
  haveI : IsProper p := IsProper.of_comp p (projectiveSpaceOver r (Spec (.of k)) ↘ Spec (.of k))
  haveI : IsFinite p := IsFinite.of_isProper_of_locallyQuasiFinite p
  have h1 := Stacks.ProjectiveSpace.isAmple_projectiveSpaceTwistingSheaf r (Spec (.of k))
  have h2 := Stacks.AmpleFiniteSurjective.isAmple_modulePullback_of_isFinite p _ h1
  exact Scheme.Modules.isAmple_of_iso e ((Stacks.AmpleBridge.isAmple_iff_isAmple X _).1 h2)

end KLOS.Lsim

end
