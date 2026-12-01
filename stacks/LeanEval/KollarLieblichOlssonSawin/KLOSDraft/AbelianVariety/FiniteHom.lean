module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Isogeny
public import StacksFrontier.AlgebraicGeometry.GroupScheme.AbelianVariety.ZPowFiniteLocallyFree

set_option maxSynthPendingDepth 3

/-!
# A finite homomorphism of abelian varieties onto an abelian variety of smaller or equal dimension
is an isogeny
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace KLOS.AV

variable {L : Type u} [Field L] {A B : Over (Spec (.of L))} [GrpObj A] [GrpObj B]
  [IsAbelianVariety L A] [IsAbelianVariety L B]

theorem surjective_of_finite_of_dim_le (h : A ⟶ B) [IsFinite h.left]
    (hd : Stacks.Groupoids.abelianVarietyDimension B ≤ Stacks.Groupoids.abelianVarietyDimension A) :
    Surjective h.left := by
  haveI : CompactSpace B.left := QuasiCompact.compactSpace_of_compactSpace B.hom
  haveI := Stacks.Groupoids.isLocallyNoetherian_left B
  haveI : IsNoetherian B.left := {}
  refine surjective_of_isFinite_of_topologicalKrullDim_le h.left
    (topologicalKrullDim_ne_top_of_isProper L B.hom) ?_
  rw [Stacks.Groupoids.topologicalKrullDim_eq_abelianVarietyDimension B,
    Stacks.Groupoids.topologicalKrullDim_eq_abelianVarietyDimension A]
  exact_mod_cast hd

end KLOS.AV

end
