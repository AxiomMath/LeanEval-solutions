module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LiftProofs.Linked.Core
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LiftProofs.Linked.ImageDimCore
public import StacksFrontier.AlgebraicGeometry.AmpleBridge.Basic

set_option maxSynthPendingDepth 3

/-!
# Image dimension of the sections vanishing on a proper closed subscheme (H6 leaf)

For `X` a normal projective variety of dimension `≥ 2`, `L` ample and `ι : T ⟶ X` a closed immersion
missing the generic point, the system `V_n = ker(Γ(X, L^n) → Γ(T, L^n|_T))` has, for `n ≫ 0`, a
rational map `X ⇢ ℙ(V_n^∨)` with image of dimension `≥ 2` (Stacks 0FD5: `X ∖ T → ℙ(V_n)` is an
immersion, so the image has dimension `dim X`).

Proved in `ImageDimCore.lean` by running the proof of `KLOS.Gen.imageDimGE_sectionsVanishingOn` with
the ideal sheaf `ι.ker` (a bridge via the reduced structure on `range ι` is not possible when `T` is
non-reduced).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Link.Lift

open KLOS.Bertini

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}

/-- **Image-dimension leaf** (EXTERNAL; Stacks 0FD5, see the module docstring). -/
theorem exists_imageDimGE_ker [IsIntegral X] (h : NPVar X k f)
    (hn2 : 2 ≤ topologicalKrullDim X) (L : X.Modules) [IsInvertibleModule X L] (hL : IsAmple X L)
    {T : Scheme.{u}} (ι : T ⟶ X) [IsClosedImmersion ι] (hη : genericPoint X ∉ Set.range ι) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ImageDimGE 2
      (LinearMap.ker (resLin (f := f) ι (tensorPowModule X L n)) :
        LinSys f (tensorPowModule X L n)) := by
  obtain ⟨M₀, hM₀⟩ := ImDim.core h hn2 L
    ((Stacks.AmpleBridge.isAmple_iff_isAmple X L).1 hL) ι hη
  exact ⟨M₀, fun n hn => hM₀ n hn⟩

end KLOS.Link.Lift

end
