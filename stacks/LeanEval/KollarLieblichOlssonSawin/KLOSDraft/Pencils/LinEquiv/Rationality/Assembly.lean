module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.Abhyankar
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearEquivalence.Setup
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.Geom.LocalAlgebra
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.Geom.Undefined

set_option maxSynthPendingDepth 3

/-!
# Assembly of book 6.1.12 (`isRationalPencil_of_smoothBasePoint`)

1. `isGeomRational_of_smoothBasePoint` (geometry → local algebra): a smooth closed base point `x`
   gives the hypotheses of `isGeomRational_of_regularLocal_undefined` for `R = 𝒪_{X,x}`:
   regular local, `k`-essentially of finite type (`X` projective over `k`), `κ(x)` finite over `k`
   (`x` closed), and "no place `V` of `F` has `V ⊆ 𝒪_{X,x}`" — if `V ⊆ 𝒪_{X,x}` then `x ∈ D_V` is the
   unique fibre through `x`; choosing a vertical `y` over a different place gives
   `F ∩ 𝒪_{X,x} ⊇ V ⊄ F ∩ 𝒪_{X,y}`, contradicting `x ∈ pencilBase F`.
   Needs: existence of a vertical prime divisor over every place of `F` (Zariski, proper `X`), and
   that `F` has ≥ 2 places.
2. `isConic_of_isGeomRational` (pure field theory).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace KLOS

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X] [IsProper f]

/-- Step 1: smooth base point ⇒ geometric rationality (Abhyankar). Statement only. -/
theorem isGeomRational_of_smoothBasePoint (hX : NPVar X k f) :
    letI := functionFieldAlgebra f
    ∀ F : IntermediateField k X.functionField, Algebra.trdeg k F = 1 → IsNonComposite F →
      HasSmoothBasePoint F → IsGeomRational.{u, u, u} F := by
  letI := functionFieldAlgebra f
  intro F h1 _ hb
  obtain ⟨x, hxB, hxc, hreg⟩ := hb
  haveI := hX.charZero
  haveI := hX.irreducible
  letI := Rat.stalkAlgebra f x
  haveI := Rat.isScalarTower_stalk f x
  haveI := Rat.essFiniteType_stalk f x
  haveI := Rat.finite_residueField_stalk f x hxc
  haveI := hreg
  refine isGeomRational_of_regularLocal_undefined.{u, u} (R := X.presheaf.stalk x)
    (K := X.functionField) F h1 ?_ ?_
  · intro a ha
    obtain ⟨c, hc⟩ := hX.algClosed (a : X.functionField) ((isAlgebraic_algebraMap_iff
      (algebraMap F X.functionField).injective).2 ha)
    exact ⟨c, Subtype.ext (by simpa using hc)⟩
  · intro V hV hk
    exact Rat.not_place_le_stalk hX F h1 hxB V ⟨hV, hk⟩

/-- **Book 6.1.12**, assembled from `isGeomRational_of_smoothBasePoint` and
`isConic_of_isGeomRational`. -/
theorem isRationalPencil_of_smoothBasePoint' (hX : NPVar X k f) :
    letI := functionFieldAlgebra f
    ∀ F : IntermediateField k X.functionField, Algebra.trdeg k F = 1 → IsNonComposite F →
      HasSmoothBasePoint F → IsRationalPencil F := by
  letI := functionFieldAlgebra f
  intro F h1 hnc hb
  haveI := hX.charZero
  refine isConic_of_isGeomRational.{u, u, u} F h1 ?_ (isGeomRational_of_smoothBasePoint hX F h1 hnc hb)
  intro a ha
  have h := hX.algClosed (a : X.functionField) ((isAlgebraic_algebraMap_iff
    (algebraMap F X.functionField).injective).2 ha)
  obtain ⟨c, hc⟩ := h
  exact ⟨c, Subtype.ext (by simpa using hc)⟩

end KLOS

end
