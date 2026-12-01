module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.Main
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.Descent
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.IsoPair

set_option maxSynthPendingDepth 3

/-!
# Definitions for Ji's field-extension step

`GeomGood`, `zs` and the transport lemma `lefschetzGood_of_iso_pair`. The dead nodes of the earlier plan
(Chow trace, Lang–Néron trace form, thin sets, `cl_kernel_extension`) were deleted; the live route is
`Ji/DescentNTD.lean` (`blueprint/B-descent.md`).
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
universe u
namespace KLOS.Ji

section Assembly
open Lefschetz Order Classical
  KLOS.LeanEvalDefs

/-- `Z → X` is `LefschetzGood` geometrically after the base change `K`. -/
def GeomGood {X Z : Scheme.{u}} {k : Type u} [Field k] (f : X ⟶ Spec (.of k)) (K : Type u)
    [Field K] [Algebra k K] (emb : Z ⟶ X) : Prop :=
  ∃ (_ : IsIntegral (Bertini.baseChange f K)) (_ : IsLocallyNoetherian (Bertini.baseChange f K))
    (_ : IsClosedImmersion (bcMap (f := f) K emb)), LefschetzGood (bcMap (f := f) K emb)

/-- `LefschetzGood` is invariant under isomorphisms of the pair `(Z ⟶ X)` (`X` normal; the
hypothesis `[IsNormal X]` is needed because `restrictDiv` chooses a local equation). -/
theorem lefschetzGood_of_iso_pair {X' X Z' Z : Scheme.{u}} [IsIntegral X'] [IsLocallyNoetherian X']
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] (emb' : Z' ⟶ X') (emb : Z ⟶ X)
    [IsClosedImmersion emb'] [IsClosedImmersion emb] (e : X' ≅ X) (eZ : Z' ≅ Z) (h : eZ.hom ≫ emb = emb' ≫ e.hom)
    (hg : LefschetzGood emb') : LefschetzGood emb :=
  IsoPair.lefschetzGood_of_iso_pair emb' emb e eZ h hg

variable {X : Scheme.{u}} {k : Type u} [Field k]

/-- Abbreviation of the good set of the dense-Lefschetz theorem. -/
abbrev zs (f : X ⟶ Spec (.of k)) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (s : Stacks.Bertini.globalSections k f L) :=
  Stacks.Divisors.zeroScheme X L (s : Γ(L, ⊤))

end Assembly

end KLOS.Ji
end
