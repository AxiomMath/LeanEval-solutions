module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.SurfaceProof.Helpers
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.G.CurveFacts
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.CurveSide.ResidueSum

set_option maxSynthPendingDepth 3

/-!
# Transfer along a closed immersion `ι : S ⟶ X`

Closures, heights, `IsReducedInter` and `KIsoPts` of points of `S` correspond to those of their
images in `X`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS

variable {S X : Scheme.{u}} (ι : S ⟶ X) [IsClosedImmersion ι]


theorem closure_singleton_map_closedImm (y : S) : closure {ι y} = ι '' closure {y} := by
  rw [← Set.image_singleton]
  exact ι.isClosedEmbedding.closure_image_eq _

theorem height_map (y : S) : height (ι y) = height y := by
  have h1 := topologicalKrullDim_closure_singleton_eq_height (ι y)
  have h2 := topologicalKrullDim_closure_singleton_eq_height y
  have hh : topologicalKrullDim ↑(closure {ι y}) = topologicalKrullDim ↑(closure {y}) := by
    rw [closure_singleton_map_closedImm]
    exact (topologicalKrullDim_eq_of_homeomorph
      (ι.isClosedEmbedding.isEmbedding.homeomorphImage _)).symm
  rw [h1, h2] at hh
  exact_mod_cast hh

theorem isReducedInter_map [IsIntegral X] [IsLocallyNoetherian X] (I : X.IdealSheafData)
    [IsReduced I.subscheme] {y c : I.subscheme}
    {D : X} (hc : (Stacks.Chow.integralComponentAt D).comap I.subschemeι =
      Stacks.Chow.integralComponentAt c) (h : IsReducedInter y c) :
    IsReducedInter (I.subschemeι y) D := by
  have := (GProofs.isReduced_pullback_comap_iff I (Stacks.Chow.integralComponentAt D) y).mp
  rw [hc] at this
  exact this h

theorem kIsoPts_map {k : Type u} [Field k] (f : X ⟶ Spec (.of k))
    {Z₁ Z₂ : Set S} (h : KIsoPts (ι ≫ f) Z₁ Z₂) : KIsoPts f (ι '' Z₁) (ι '' Z₂) := by
  have hinj : Function.Injective ι := ι.isClosedEmbedding.injective
  obtain ⟨β, hβ⟩ := h
  refine ⟨(Equiv.Set.image ι Z₁ hinj).symm.trans (β.trans (Equiv.Set.image ι Z₂ hinj)), ?_⟩
  rintro ⟨_, w, hw, rfl⟩
  have hb : ((Equiv.Set.image ι Z₁ hinj).symm.trans (β.trans (Equiv.Set.image ι Z₂ hinj))
      ⟨ι w, w, hw, rfl⟩).1 = ι (β ⟨w, hw⟩).1 := by
    have : (Equiv.Set.image ι Z₁ hinj).symm ⟨ι w, w, hw, rfl⟩ = ⟨w, hw⟩ := by
      rw [Equiv.symm_apply_eq]; rfl
    simp only [Equiv.trans_apply, this]; rfl
  letI := residueAlgebra f (ι w)
  letI := residueAlgebra (ι ≫ f) w
  letI := residueAlgebra f (ι (β ⟨w, hw⟩).1)
  letI := residueAlgebra (ι ≫ f) (β ⟨w, hw⟩).1
  obtain ⟨e1⟩ := nonempty_residueField_algEquiv ι f w
  obtain ⟨e3⟩ := nonempty_residueField_algEquiv ι f (β ⟨w, hw⟩).1
  obtain ⟨e2⟩ := hβ ⟨w, hw⟩
  rw [hb]
  exact ⟨(e1.trans e2).trans e3.symm⟩

end KLOS

end
