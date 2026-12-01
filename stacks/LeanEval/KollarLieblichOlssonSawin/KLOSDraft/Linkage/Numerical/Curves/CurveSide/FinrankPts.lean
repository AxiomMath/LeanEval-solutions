module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.PtsDeg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.PowerDegree
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.CurveSide.ResidueSum
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassOfSection
public import StacksFrontier.AlgebraicGeometry.ResolutionsAndBounds.IdealSheafStalk
public import StacksFrontier.AlgebraicGeometry.Variety.Curve.DivisorDegree

set_option maxSynthPendingDepth 3

/-!
# Dimension of sections on a reduced intersection

If the scheme-theoretic intersection `C ∩ G` is reduced and finite over `k`, then
`dim_k Γ(C ∩ G, 𝒪)` equals the sum of the residue degrees over the points of `C ∩ G`, i.e.
`ptsDeg f (closure {c} ∩ closure {g})`.

## Main results
* `KLOS.finrank_globalSections_comap_eq_ptsDeg` : `finrank_k Γ(C ∩ G, ⊤) = ptsDeg f (C ∩ G)`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X] [IsProper f]


variable (N : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 N]
  (σ : Γ(N, ⊤)) (g : X) (m : ℕ)

/-- For a reduced scheme-theoretic intersection, `dim_k Γ(C ∩ G, 𝒪) = Σ_{z ∈ C ∩ G} [κ(z):k]`. -/
theorem finrank_globalSections_comap_eq_ptsDeg (c : X)
    [IsFinite (((Stacks.Chow.integralComponentAt g).comap
      (Stacks.Chow.integralComponentAt c).subschemeι).subschemeι ≫
        ((Stacks.Chow.integralComponentAt c).subschemeι ≫ f))]
    (hred : IsReducedInter c g) :
    letI := idealSubschemeAlgebra ((Stacks.Chow.integralComponentAt c).subschemeι ≫ f)
      ((Stacks.Chow.integralComponentAt g).comap (Stacks.Chow.integralComponentAt c).subschemeι)
    Module.finrank k Γ(((Stacks.Chow.integralComponentAt g).comap
      (Stacks.Chow.integralComponentAt c).subschemeι).subscheme, ⊤) =
      ptsDeg f (closure {c} ∩ closure {g}) := by
  haveI : IsReduced ((Stacks.Chow.integralComponentAt g).comap
      (Stacks.Chow.integralComponentAt c).subschemeι).subscheme := by
    haveI : IsReduced (Limits.pullback (Stacks.Chow.integralComponentAt c).subschemeι
      (Stacks.Chow.integralComponentAt g).subschemeι) := hred
    exact isReduced_of_isOpenImmersion ((Stacks.Chow.integralComponentAt g).comapIso
      (Stacks.Chow.integralComponentAt c).subschemeι).hom
  refine (finrank_globalSections_eq_finsum_of_isFinite _).trans ?_
  have hr : Set.range (((Stacks.Chow.integralComponentAt g).comap
      (Stacks.Chow.integralComponentAt c).subschemeι).subschemeι ≫
        (Stacks.Chow.integralComponentAt c).subschemeι) = closure {c} ∩ closure {g} := by
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
      Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.support_comap,
      TopologicalSpace.Closeds.coe_preimage, Set.image_preimage_eq_inter_range,
      Scheme.IdealSheafData.range_subschemeι, Stacks.Chow.coe_support_integralComponentAt,
      Stacks.Chow.coe_support_integralComponentAt, Set.inter_comm]
  rw [← hr, ← finsum_finrank_residueField_eq_ptsDeg_range, Category.assoc]


end KLOS

end
