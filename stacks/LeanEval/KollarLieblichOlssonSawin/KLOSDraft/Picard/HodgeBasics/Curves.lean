module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.HodgeBasics.ImageInst
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.Pullback
public import StacksFrontier.AlgebraicGeometry.Curves.GenusZeroProjectiveLine
public import StacksFrontier.AlgebraicGeometry.Properties.DimensionFunctionClosure
public import StacksFrontier.AlgebraicGeometry.SchemeTheoreticImage.Reduced

set_option maxSynthPendingDepth 3

/-!
# Lifting curves along a proper birational morphism (helpers for `Picard/Hodge`)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS

variable {k : Type u} [Field k]

/-- The reduced induced structure on the closure of a point has the dimension of that closure,
which is the height of the point. -/
theorem topologicalKrullDim_integralComponentAt {A : Scheme.{u}} (x : A) :
    topologicalKrullDim (Stacks.Chow.integralComponentAt x).subscheme =
      (Order.height x : WithBot ℕ∞) := by
  have hrange : Set.range (Stacks.Chow.integralComponentAt x).subschemeι.base =
      closure ({x} : Set A) := by
    rw [Scheme.IdealSheafData.range_subschemeι, Stacks.Chow.coe_support_integralComponentAt]
  rw [← topologicalKrullDim_closure_singleton_eq_height]
  calc topologicalKrullDim (Stacks.Chow.integralComponentAt x).subscheme
      = topologicalKrullDim (Set.univ : Set (Stacks.Chow.integralComponentAt x).subscheme) :=
        (IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ _).isHomeomorph).symm
    _ = topologicalKrullDim (Set.range (Stacks.Chow.integralComponentAt x).subschemeι.base) := by
        rw [← Set.image_univ]
        exact ((Stacks.Chow.integralComponentAt x).subschemeι.isClosedEmbedding.homeomorphImage
          Set.univ).isHomeomorph.topologicalKrullDim_eq
    _ = topologicalKrullDim (closure ({x} : Set A)) := by rw [hrange]

open Stacks.Chow in
theorem cycleDegree_eq_intersectionNumber {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} [IsProper f]
    (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (x : X) (d : ℕ) (hd : (height x).toNat = d)
    (hdim : topologicalKrullDim (integralComponentAt x).subscheme ≤ d) :
    cycleDegree k f L x =
      intersectionNumber k f (integralComponentAt x).subschemeι d hdim (fun _ => L) := by
  subst hd
  simp [cycleDegree, hdim]

theorem degreeOver_toImage_pos {X Xt Z : Scheme.{u}} {f : X ⟶ Spec (.of k)}
    {ft : Xt ⟶ Spec (.of k)} [IsProper f] [IsProper ft] (π : Xt ⟶ X) [IsProper π] (hπ : π ≫ f = ft)
    (i : Z ⟶ Xt) [IsClosedImmersion i] [IsIntegral Z]
    (hZ : topologicalKrullDim Z = ((1 : ℕ) : WithBot ℕ∞))
    (hIm : topologicalKrullDim (i ≫ π).image = ((1 : ℕ) : WithBot ℕ∞)) :
    [LocallyOfFiniteType (i ≫ π).toImage] → 0 < degreeOver (i ≫ π).toImage := by
  intro hlft
  obtain ⟨h1, h3, h4, h5⟩ := image_instances (k := k) π hπ i
  haveI := h1; haveI := h4
  haveI : IsCurve k (i ≫ ft) := { topologicalKrullDim_eq_one := by simpa using hZ }
  haveI : IsCurve k ((i ≫ π).imageι ≫ f) := { topologicalKrullDim_eq_one := by simpa using hIm }
  exact degreeOver_pos_of_isCurve (i ≫ ft) ((i ≫ π).imageι ≫ f) (i ≫ π).toImage
    (by rw [← Category.assoc, Scheme.Hom.toImage_imageι, Category.assoc, hπ])

open Stacks.Chow in
theorem intersectionNumber_eq_zero_of_lift {X Xt Z : Scheme.{u}} {f : X ⟶ Spec (.of k)}
    {ft : Xt ⟶ Spec (.of k)} [IsProper f] [IsProper ft] (π : Xt ⟶ X) [IsProper π] (hπ : π ≫ f = ft)
    (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (z : X) (i : Z ⟶ Xt) [IsClosedImmersion i] [IsIntegral Z]
    (hZ : topologicalKrullDim Z = ((1 : ℕ) : WithBot ℕ∞))
    (hker : (i ≫ π).ker = integralComponentAt z)
    (hC : topologicalKrullDim (integralComponentAt z).subscheme = ((1 : ℕ) : WithBot ℕ∞))
    (h : intersectionNumber k ft i 1 hZ.le (fun _ => (Scheme.Modules.pullback π).obj L) = 0) :
    intersectionNumber k f (integralComponentAt z).subschemeι 1 hC.le (fun _ => L) = 0 := by
  obtain ⟨h1, h3, h4, h5⟩ := image_instances (k := k) π hπ i
  haveI := h1; haveI := h3; haveI := h4; haveI := h5
  have hIm : topologicalKrullDim (i ≫ π).image = ((1 : ℕ) : WithBot ℕ∞) := by
    change topologicalKrullDim (i ≫ π).ker.subscheme = _
    rw [hker]; exact hC
  have hpull := intersectionNumber_pullback_eq_degreeOver_mul k ft f π hπ i 1 hZ
    (fun _ => L) hIm
  have hint : intersectionNumber k f (i ≫ π).imageι 1 hIm.le (fun _ => L) =
      intersectionNumber k f (integralComponentAt z).subschemeι 1 hC.le (fun _ => L) :=
    intersectionNumber_congr_ideal k f hker 1 hIm.le hC.le _
  have hpos : 0 < degreeOver (i ≫ π).toImage := by haveI := (image_instances (k := k) π hπ i).2.2.1; exact degreeOver_toImage_pos (k := k) π hπ i hZ hIm
  rw [hpull, hint] at h
  have := (mul_eq_zero.mp h).resolve_left (by exact_mod_cast hpos.ne')
  exact this

open Stacks.Chow in
/-- If a point `w` over `z` has the same height `1`, the degree of `π^*L` at `w` is a positive
multiple of that of `L` at `z`; so vanishing at `w` gives vanishing at `z`. -/
theorem cycleDegree_eq_zero_of_lift {X Xt : Scheme.{u}} {f : X ⟶ Spec (.of k)}
    {ft : Xt ⟶ Spec (.of k)} [IsProper f] [IsProper ft] (π : Xt ⟶ X) [IsProper π]
    (hπ : π ≫ f = ft)
    (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (z : X) (hz : height z = 1) (w : Xt) (hwz : π w = z) (hw : height w = 1)
    (h : cycleDegree k ft ((Scheme.Modules.pullback π).obj L) w = 0) :
    cycleDegree k f L z = 0 := by
  have hZ : topologicalKrullDim (integralComponentAt w).subscheme = ((1 : ℕ) : WithBot ℕ∞) := by
    rw [topologicalKrullDim_integralComponentAt, hw]; rfl
  have hC : topologicalKrullDim (integralComponentAt z).subscheme = ((1 : ℕ) : WithBot ℕ∞) := by
    rw [topologicalKrullDim_integralComponentAt, hz]; rfl
  haveI : IsIntegral (integralComponentAt w).subscheme := isIntegral_integralComponentAt w
  have hnw : (height w).toNat = 1 := by rw [hw]; rfl
  have hnz : (height z).toNat = 1 := by rw [hz]; rfl
  rw [cycleDegree_eq_intersectionNumber _ w 1 hnw hZ.le] at h
  rw [cycleDegree_eq_intersectionNumber _ z 1 hnz hC.le]
  have hker : ((integralComponentAt w).subschemeι ≫ π).ker = integralComponentAt z := by
    rw [Scheme.Hom.ker_eq_vanishingIdeal_closure_range]
    unfold integralComponentAt
    congr 1
    refine TopologicalSpace.Closeds.ext ?_
    have hr : Set.range (integralComponentAt w).subschemeι = closure {w} := by
      rw [Scheme.IdealSheafData.range_subschemeι, coe_support_integralComponentAt]
    show closure (Set.range ((integralComponentAt w).subschemeι ≫ π)) = closure {z}
    rw [← hwz]
    have : Set.range ((integralComponentAt w).subschemeι ≫ π) = π '' closure {w} := by
      rw [← hr, ← Set.range_comp]; rfl
    rw [this, closure_image_closure π.continuous, Set.image_singleton]
  exact intersectionNumber_eq_zero_of_lift π hπ L z _ hZ hker hC h

end KLOS

end
