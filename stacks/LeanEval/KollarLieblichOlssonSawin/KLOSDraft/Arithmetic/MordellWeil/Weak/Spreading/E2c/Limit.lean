module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Spreading.E2c.Diagram
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Spreading.E2c.BaseChange
public import StacksFrontier.AlgebraicGeometry.ProperLimitStage.SeparatedModel

set_option maxSynthPendingDepth 3

/-!
# `Spec K' = lim Spec R[1/t]`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.MordellWeil.Weak.Spreading.E2c

variable {R : Type u} [CommRing R] [IsDomain R] {K' : Type u} [Field K'] [Algebra R K']
  [IsFractionRing R K']

/-- The scheme diagram `t ↦ Spec R[1/t]`. -/
def locDiagram (s : R) : (Idx s)ᵒᵖ ⥤ Scheme.{u} := (locFunctor s).op ⋙ Scheme.Spec

/-- The cone with vertex `Spec K'`. -/
def locCone (s : R) : Cone (locDiagram s) := Scheme.Spec.mapCone (locCocone (K' := K') s).op

/-- For `s ≠ 0`, the cone `locCone s` with vertex `Spec K'` is a limit of the diagram `t ↦ Spec R[1/t]`, since `Spec` turns the colimit `locCoconeIsColimit` into a limit. -/
def locConeIsLimit (s : R) (hs : s ≠ 0) : IsLimit (locCone (K' := K') s) :=
  isLimitOfPreserves Scheme.Spec (locCoconeIsColimit (K' := K') s hs).op

instance (s : R) [Nonempty (Idx s)] : IsCofiltered (Idx s)ᵒᵖ := inferInstance

instance (s : R) {i j : (Idx s)ᵒᵖ} (g : i ⟶ j) : IsAffineHom ((locDiagram s).map g) := by
  unfold locDiagram
  infer_instance

example (s : R) : EssentiallySmall.{u} (Idx s)ᵒᵖ := inferInstance

theorem locCone_π (s : R) (t : Idx s) :
    (locCone (K' := K') s).π.app (Opposite.op t) =
      Spec.map (CommRingCat.ofHom (toFrac K' t.2.1)) := rfl

theorem locDiagram_map (s : R) {a b : Idx s} (h : a ≤ b) :
    (locDiagram s).map (homOfLE h).op =
      Spec.map (CommRingCat.ofHom (transition h)) := rfl

end KLOS.MordellWeil.Weak.Spreading.E2c

end
