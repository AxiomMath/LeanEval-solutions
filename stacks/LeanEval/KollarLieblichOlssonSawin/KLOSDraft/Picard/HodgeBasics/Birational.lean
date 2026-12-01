module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Defs
public import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.Basic
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.ChowDegree
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.FiniteDominant

set_option maxSynthPendingDepth 3

/-!
# Basic facts on proper birational morphisms of integral schemes (helpers for `Picard/Hodge`)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS

variable {X Xt : Scheme.{u}} [IsIntegral X] [IsIntegral Xt]

theorem genericPoint_mem_genericPoints (Y : Scheme.{u}) [IsIntegral Y] :
    genericPoint Y ∈ genericPoints Y := by
  rw [genericPoints_eq_singleton]; rfl

end KLOS

namespace AlgebraicGeometry

open KLOS

variable {X Xt : Scheme.{u}} [IsIntegral X] [IsIntegral Xt]

/-- A birational morphism of integral schemes maps the generic point to the generic point. -/
theorem IsBirational.map_genericPoint' {π : Xt ⟶ X} (h : IsBirational π) :
    π (genericPoint Xt) = genericPoint X := by
  have h1 := h.bijOn.mapsTo (genericPoint_mem_genericPoints Xt)
  rwa [genericPoints_eq_singleton] at h1

theorem IsBirational.isDominant' {π : Xt ⟶ X} (h : IsBirational π) : IsDominant π := by
  rw [isDominant_iff]
  have : genericPoint X ∈ Set.range π := ⟨genericPoint Xt, h.map_genericPoint'⟩
  rw [DenseRange, dense_iff_closure_eq, Set.eq_univ_iff_forall]
  intro x
  have h1 : closure {genericPoint X} = Set.univ := (genericPoint_spec X).def
  have h2 : x ∈ closure {genericPoint X} := by rw [h1]; trivial
  exact closure_mono (Set.singleton_subset_iff.mpr this) h2

theorem IsBirational.surjective' {π : Xt ⟶ X} [IsProper π] (h : IsBirational π) :
    Function.Surjective π := by
  haveI := h.isDominant'
  have hc : IsClosed (Set.range π) := π.isClosedMap.isClosed_range
  have hd : Dense (Set.range π) := (isDominant_iff π).mp this
  intro x
  have := hc.closure_eq ▸ hd.closure_eq
  exact (Set.eq_univ_iff_forall.mp this) x

theorem IsBirational.degreeOver_eq_one' {π : Xt ⟶ X} (h : IsBirational π) [LocallyOfFiniteType π]
    [IsDominant π] : degreeOver π = 1 := by
  haveI := h.isIso_stalkMap (genericPoint Xt) (genericPoint_mem_genericPoints Xt)
  rw [degreeOver, Stacks.Chow.finrank_functionField_eq_residueDegree π,
    residueDegree_eq_one_of_isIso_stalkMap π (genericPoint Xt)]

end AlgebraicGeometry

end
