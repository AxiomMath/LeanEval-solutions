module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.S2Proofs.Morphism
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.S2Proofs.Integral

set_option maxSynthPendingDepth 3

/-!
# S2 proofs: `D_c ∩ U` is of finite type over `k` and noetherian
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Polynomial

universe u

namespace KLOS.S893

variable {C : Scheme.{u}} {k : Type u} [Field k] {fC : C ⟶ Spec (.of k)}
  {L : C.Modules} [SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 L] {m₁ : ℕ}

theorem Pencil.locallyOfFiniteType_Yf [LocallyOfFiniteType fC] (P : Pencil L m₁) (c : C) :
    LocallyOfFiniteType (P.Yf fC c) := by
  unfold Pencil.Yf
  have h1 : LocallyOfFiniteType (((Stacks.Chow.integralComponentAt c).subschemeι ⁻¹ᵁ P.U).ι) :=
    inferInstance
  have h2 : LocallyOfFiniteType ((Stacks.Chow.integralComponentAt c).subschemeι ≫ fC) :=
    inferInstance
  exact MorphismProperty.comp_mem (@LocallyOfFiniteType) _ _ h1 h2

theorem Pencil.noetherianSpace_Y [IsProper fC] (P : Pencil L m₁) (c : C) :
    TopologicalSpace.NoetherianSpace (P.Y c) := by
  haveI : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian fC
  haveI : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace fC
  haveI : IsNoetherian C := ⟨⟩
  haveI : TopologicalSpace.NoetherianSpace C := inferInstance
  let j : P.Y c ⟶ C := ((Stacks.Chow.integralComponentAt c).subschemeι ⁻¹ᵁ P.U).ι ≫
    (Stacks.Chow.integralComponentAt c).subschemeι
  have : Topology.IsEmbedding j :=
    (Stacks.Chow.integralComponentAt c).subschemeι.isClosedEmbedding.isEmbedding.comp
      (((Stacks.Chow.integralComponentAt c).subschemeι ⁻¹ᵁ P.U).ι.isOpenEmbedding.isEmbedding)
  exact this.isInducing.noetherianSpace

theorem Pencil.quasiCompact_Yg [IsProper fC] (P : Pencil L m₁) (c : C) :
    QuasiCompact (P.Yg fC c) := by
  haveI := Pencil.noetherianSpace_Y (fC := fC) P c
  infer_instance

end KLOS.S893

end
