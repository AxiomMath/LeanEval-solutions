module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Inverse.Graph
public import StacksFrontier.AlgebraicGeometry.Cube.GeometricallyIntegralProduct

set_option maxSynthPendingDepth 3

/-!
# Products of abelian varieties and rational points
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry MonObj

namespace KLOS.AV

variable {k : Type u} [Field k]

/-- The product of two abelian varieties is an abelian variety. -/
instance isAbelianVariety_tensor {A B : Over (Spec (.of k))} [GrpObj A] [GrpObj B]
    [IsAbelianVariety k A] [IsAbelianVariety k B] : IsAbelianVariety k (A ⊗ B) := by
  haveI : IsProper (A ⊗ B).hom := inferInstance
  haveI : GeometricallyIntegral (A ⊗ B).hom :=
    inferInstanceAs (GeometricallyIntegral (pullback.fst A.hom B.hom ≫ A.hom))
  haveI : IsIntegral (A ⊗ B).left :=
    GeometricallyIntegral.isIntegral_of_subsingleton (A ⊗ B).hom
  haveI : LocallyOfFiniteType (A ⊗ B).hom := inferInstance
  haveI : IsVariety k (A ⊗ B).hom := {}
  haveI : IsProperVariety k (A ⊗ B).hom := {}
  exact ⟨⟩

/-- A nonempty `k`-scheme locally of finite type, `k` algebraically closed, has a rational
point. -/
theorem exists_rational_point [IsAlgClosed k] (U : Over (Spec (.of k))) [Nonempty U.left]
    [LocallyOfFiniteType U.hom] : ∃ u₀ : Spec (.of k) ⟶ U.left, u₀ ≫ U.hom = 𝟙 _ := by
  haveI : JacobsonSpace U.left := LocallyOfFiniteType.jacobsonSpace U.hom
  have hne : ∃ x : U.left, IsClosed {x} := by
    by_contra h
    push_neg at h
    have h2 : closedPoints U.left = ∅ := by
      ext z; simpa [mem_closedPoints_iff] using h z
    have := closure_closedPoints (X := U.left)
    rw [h2, closure_empty] at this
    obtain ⟨z⟩ := ‹Nonempty U.left›
    exact absurd (this ▸ Set.mem_univ z) (Set.notMem_empty z)
  obtain ⟨x, hx⟩ := hne
  exact ⟨pointOfClosedPoint U.hom x hx, pointOfClosedPoint_comp U.hom x hx⟩

/-- The pullback functor sends homomorphisms to homomorphisms (stated here, away from other
instances on `(Over.pullback f).obj A`). -/
theorem isMonHom_pullback_map {S X : Scheme.{u}} (f : X ⟶ S) {A B : Over S} [GrpObj A] [GrpObj B]
    (h : A ⟶ B) [IsMonHom h] : IsMonHom ((Over.pullback f).map h) := inferInstance

end KLOS.AV

end
