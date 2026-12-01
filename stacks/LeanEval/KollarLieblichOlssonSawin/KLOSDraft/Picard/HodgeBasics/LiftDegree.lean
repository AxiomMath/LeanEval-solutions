module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.HodgeBasics.Lift

set_option maxSynthPendingDepth 3

/-!
# Degree of a pullback at a lifted curve (helper for `Prop648/Hodge/SurfaceReduction`)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS

variable {k : Type u} [Field k]

open Stacks.Chow in
/-- If `w` is a curve point over the curve point `z`, then `deg_{π*L}(w) = μ deg_L(z)` with
`μ = deg(w/z) > 0` independent of `L`. -/
theorem cycleDegree_pullback_lift {X Xt : Scheme.{u}} {f : X ⟶ Spec (.of k)}
    {ft : Xt ⟶ Spec (.of k)} [IsProper f] [IsProper ft] (π : Xt ⟶ X) [IsProper π]
    (hπ : π ≫ f = ft) (z : X) (hz : height z = 1) (w : Xt) (hwz : π w = z) (hw : height w = 1) :
    ∃ μ : ℤ, 0 < μ ∧ ∀ (L : X.Modules)
      [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L],
      cycleDegree k ft ((Scheme.Modules.pullback π).obj L) w = μ * cycleDegree k f L z := by
  have hZ : topologicalKrullDim (integralComponentAt w).subscheme = ((1 : ℕ) : WithBot ℕ∞) := by
    rw [topologicalKrullDim_integralComponentAt, hw]; rfl
  have hC : topologicalKrullDim (integralComponentAt z).subscheme = ((1 : ℕ) : WithBot ℕ∞) := by
    rw [topologicalKrullDim_integralComponentAt, hz]; rfl
  haveI : IsIntegral (integralComponentAt w).subscheme := isIntegral_integralComponentAt w
  have hnw : (height w).toNat = 1 := by rw [hw]; rfl
  have hnz : (height z).toNat = 1 := by rw [hz]; rfl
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
  obtain ⟨h1, h3, h4, h5⟩ := image_instances (k := k) π hπ (integralComponentAt w).subschemeι
  haveI := h1; haveI := h3; haveI := h4; haveI := h5
  have hIm : topologicalKrullDim ((integralComponentAt w).subschemeι ≫ π).image =
      ((1 : ℕ) : WithBot ℕ∞) := by
    change topologicalKrullDim ((integralComponentAt w).subschemeι ≫ π).ker.subscheme = _
    rw [hker]; exact hC
  have hpos : 0 < degreeOver ((integralComponentAt w).subschemeι ≫ π).toImage :=
    degreeOver_toImage_pos (k := k) π hπ _ hZ hIm
  refine ⟨(degreeOver ((integralComponentAt w).subschemeι ≫ π).toImage : ℤ), by exact_mod_cast hpos,
    fun L _ => ?_⟩
  rw [cycleDegree_eq_intersectionNumber _ w 1 hnw hZ.le,
    cycleDegree_eq_intersectionNumber _ z 1 hnz hC.le]
  have hpull := intersectionNumber_pullback_eq_degreeOver_mul k ft f π hπ
    (integralComponentAt w).subschemeι 1 hZ (fun _ => L) hIm
  have hint : intersectionNumber k f ((integralComponentAt w).subschemeι ≫ π).imageι 1 hIm.le
      (fun _ => L) =
      intersectionNumber k f (integralComponentAt z).subschemeι 1 hC.le (fun _ => L) :=
    intersectionNumber_congr_ideal k f hker 1 hIm.le hC.le _
  rw [hpull, hint]

end KLOS

end
