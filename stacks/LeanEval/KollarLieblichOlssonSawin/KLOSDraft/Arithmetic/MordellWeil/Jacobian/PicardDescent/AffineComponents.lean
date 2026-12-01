module

public import StacksFrontier.AlgebraicGeometry.PicardScheme.CurvePicard.PicardCurveRepresentable
public import StacksFrontier.AlgebraicGeometry.PicardScheme.CurvePicard.Jacobian
public import StacksFrontier.AlgebraicGeometry.PicardScheme.CurvePicard.DegreeComponentProper
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Jacobian.PicardDescent.AffineFinite

set_option maxSynthPendingDepth 3

/-!
# Affine opens containing finite sets of points of the Picard scheme

The reduction to the degree components `Pic^d`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.PicardFunctor Opposite

universe u

namespace KLOS.MordellWeil.Jacobian.PicDescent

variable {k : Type u} [Field k] (B : BigFppfSite.{u}) {X : Scheme.{u}} (hX : B.Contains X)
  (hk : B.Contains (Spec (.of k))) (f : B.obj hX ⟶ B.obj hk)
  [IsCurve k (B.inclusion.map f)] [GeometricallyIrreducible (B.inclusion.map f)]
  [Smooth (B.inclusion.map f)] [IsProper (B.inclusion.map f)]
  [IsProjectiveVariety k (B.inclusion.map f)]
  (σ : Spec (.of k) ⟶ X) (hσ : σ ≫ B.inclusion.map f = 𝟙 _)
  [(picardFunctor B hX hk f).IsRepresentable]

/-- **Finite sets of points of the Picard scheme lie in an affine open, given the same for each
degree component.** -/
theorem exists_isAffineOpen_forall_mem_picardScheme_of_degreeComponents
    (h : ∀ (d : ℤ) (E : Set (picardDegreeLocus B hX hk f σ hσ d).toScheme), E.Finite →
      ∃ U : (picardDegreeLocus B hX hk f σ hσ d).toScheme.Opens, IsAffineOpen U ∧
        E ⊆ (U : Set _))
    {n : ℕ} (v : Fin n → picardScheme B hX hk f) :
    ∃ U : (picardScheme B hX hk f).Opens, IsAffineOpen U ∧ ∀ i, v i ∈ U := by
  refine exists_isAffineOpen_forall_mem_of_disjoint_cover
    (picardDegreeLocus B hX hk f σ hσ)
    (fun a b hab => disjoint_picardDegreeLocus B hX hk f σ hσ hab)
    (fun x => ?_) (fun d E hE hEd => ?_) v
  · have : x ∈ ⨆ d, picardDegreeLocus B hX hk f σ hσ d := by
      rw [iSup_picardDegreeLocus]; trivial
    exact TopologicalSpace.Opens.mem_iSup.1 this
  · let W := picardDegreeLocus B hX hk f σ hσ d
    obtain ⟨U, hU, hEU⟩ := h d (W.ι ⁻¹' E)
      (hE.preimage W.ι.isOpenEmbedding.injective.injOn)
    refine ⟨W.ι ''ᵁ U, ?_, ?_, fun x hx => ?_⟩
    · exact (Scheme.Hom.isAffineOpen_iff_of_isOpenImmersion W.ι).2 hU
    · exact (Scheme.Hom.image_le_opensRange _ _).trans (le_of_eq W.opensRange_ι)
    · obtain ⟨y, hy⟩ : x ∈ Set.range W.ι := by
        rw [Scheme.Opens.range_ι]; exact hEd hx
      subst hy
      exact ⟨y, hEU hx, rfl⟩

end KLOS.MordellWeil.Jacobian.PicDescent

end
