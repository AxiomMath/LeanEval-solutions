module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.HodgeBasics.Birational
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.HodgeBasics.Curves
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.HodgeBasics.DimRel
public import StacksFrontier.AlgebraicGeometry.Chow.DominantPrimeCycle
public import StacksFrontier.AlgebraicGeometry.Chow.Setup.JacobsonDimension

set_option maxSynthPendingDepth 3

/-!
# Lifting a curve along a proper surjective morphism (helper for `Picard/Hodge`)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS

variable {k : Type u} [Field k]

private theorem homeomorph_fiber_apply {X Y : Scheme.{u}} (f : X ⟶ Y) (y : Y) (z : f.fiber y)
    (hset : f.base ⁻¹' {y} = f.base ⁻¹' {f.base (f.fiberι y z)}) :
    ((f.fiberHomeo y).trans
        ((Homeomorph.setCongr hset).trans (f.fiberHomeo _).symm)) z =
      f.asFiber (f.fiberι y z) := by
  apply (f.fiberι (f.base (f.fiberι y z))).isEmbedding.injective
  rw [Scheme.Hom.fiberι_asFiber]
  show f.fiberι _ ((f.fiberHomeo _).symm _) = _
  rw [Scheme.Hom.fiberι_fiberHomeo_symm]
  rfl

/-- A proper surjective morphism has, above every point `y` of the target, a point whose residue
field is finite over that of `y`. -/
theorem exists_point_over_finite_residueField' {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f]
    (y : Y) (hs : y ∈ Set.range f.base) :
    ∃ x : X, f.base x = y ∧
      letI := (f.residueFieldMap x).hom.toAlgebra
      Module.Finite (Y.residueField (f.base x)) (X.residueField x) := by
  classical
  obtain ⟨x₀, hx₀⟩ := hs
  have : Nonempty (f.fiber y) := ⟨(f.fiberHomeo _).symm ⟨x₀, hx₀⟩⟩
  obtain ⟨y', -, hyClosed⟩ :=
    nonempty_inter_closedPoints (X := f.fiber y) (Z := Set.univ)
      Set.univ_nonempty isClosed_univ.isLocallyClosed
  have hxη : f.base (f.fiberι y y') = y := by
    have hmem : f.fiberι y y' ∈ f.base ⁻¹' {y} := by
      rw [← f.range_fiberι y]
      exact Set.mem_range_self y'
    exact hmem
  refine ⟨f.fiberι y y', hxη, ?_⟩
  refine (isClosed_asFiber_iff_finite_residueField f (f.fiberι y y')).mp ?_
  have hset : f.base ⁻¹' {y} = f.base ⁻¹' {f.base (f.fiberι y y')} := by rw [hxη]
  simpa only [Set.image_singleton, homeomorph_fiber_apply f y y' hset] using
    ((f.fiberHomeo y).trans
      ((Homeomorph.setCongr hset).trans (f.fiberHomeo _).symm)).isClosedMap _ hyClosed

theorem exists_point_over_finite_residueField {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f]
    (hs : Function.Surjective f) (y : Y) :
    ∃ x : X, f.base x = y ∧
      letI := (f.residueFieldMap x).hom.toAlgebra
      Module.Finite (Y.residueField (f.base x)) (X.residueField x) :=
  exists_point_over_finite_residueField' f y (hs y)

open Stacks.Chow in
theorem exists_lift_height' {X Xt : Scheme.{u}} {f : X ⟶ Spec (.of k)}
    {ft : Xt ⟶ Spec (.of k)} [IsProper f] [IsProper ft] (π : Xt ⟶ X) [IsProper π]
    (hπ : π ≫ f = ft) (z : X) (hs : z ∈ Set.range π.base) (hz : height z = 1) :
    ∃ w : Xt, π w = z ∧ height w = 1 := by
  obtain ⟨w, hwz, hfin⟩ := exists_point_over_finite_residueField' π z hs
  refine ⟨w, hwz, ?_⟩
  have hrd := Stacks.Chow.relativeDimension_eq_of_finite_residueField
    (fieldChowSituation k).dimensionFunction f π w hfin
  rw [hπ, hwz] at hrd
  have h1 := dim_integralComponentAt_eq_relativeDimension ft w
  have h2 := dim_integralComponentAt_eq_relativeDimension f z
  rw [topologicalKrullDim_integralComponentAt] at h1 h2
  rw [hrd, ← h2, hz] at h1
  exact_mod_cast h1

theorem exists_lift_height {X Xt : Scheme.{u}} {f : X ⟶ Spec (.of k)}
    {ft : Xt ⟶ Spec (.of k)} [IsProper f] [IsProper ft] (π : Xt ⟶ X) [IsProper π]
    (hπ : π ≫ f = ft) (hs : Function.Surjective π) (z : X) (hz : height z = 1) :
    ∃ w : Xt, π w = z ∧ height w = 1 :=
  exists_lift_height' π hπ z (hs z) hz

end KLOS

end
