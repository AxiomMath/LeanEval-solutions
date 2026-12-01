module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.Nodes
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LinkProofs.Wire
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.SchemeLEProofs.KerK
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LiftProofs.Trace
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LiftProofs.Glue

set_option maxSynthPendingDepth 3

/-!
# Gluing on the scheme-theoretic union of two closed subschemes (nonreduced case)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample

universe u

namespace KLOS.Link.SLE

variable {X : Scheme.{u}}

/-- In the scheme-theoretic union `U` (with `ker ι = ker ι₁ ⊓ ker ι₂`) of two closed subschemes
`T₁, T₂` the kernels of `T_i → U` meet in `⊥` (no reducedness needed). -/
theorem ker_inf_ker_eq_bot_of_union {T₁ T₂ U : Scheme.{u}} (ι₁ : T₁ ⟶ X) (ι₂ : T₂ ⟶ X) (ι : U ⟶ X)
    [IsClosedImmersion ι] (g₁ : T₁ ⟶ U) (g₂ : T₂ ⟶ U) (e₁ : g₁ ≫ ι = ι₁) (e₂ : g₂ ≫ ι = ι₂)
    (hK : ι.ker = ι₁.ker ⊓ ι₂.ker) [IsClosedImmersion g₁] [IsClosedImmersion g₂] :
    g₁.ker ⊓ g₂.ker = ⊥ := by
  set D := g₁.ker ⊓ g₂.ker with hD
  have hm : D.map ι = ι.ker := by
    apply le_antisymm
    · rw [hK, ← e₁, ← e₂, Scheme.Hom.ker_comp, Scheme.Hom.ker_comp]
      exact le_inf (Scheme.IdealSheafData.map_mono ι inf_le_left)
        (Scheme.IdealSheafData.map_mono ι inf_le_right)
    · rw [← Scheme.IdealSheafData.map_bot]
      exact Scheme.IdealSheafData.map_mono ι bot_le
  have hiso : IsIso D.subschemeι := by
    refine IsClosedImmersion.isIso_of_ker_eq (D.subschemeι ≫ ι) ι D.subschemeι rfl ?_
    rw [Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι, hm]
  have := Scheme.Hom.ker_eq_bot_of_isIso D.subschemeι
  rwa [Scheme.IdealSheafData.ker_subschemeι] at this

/-- The nonvanishing locus of a restricted section is the preimage of that of the section. -/
theorem nv_resAlong (L : X.Modules) [IsInvertibleModule X L] {S T : Scheme.{u}} (ιS : S ⟶ X)
    (g : T ⟶ S) (m : ℕ) (s : SecAlong ιS L m) :
    nonvanishingLocus _ (resAlong ιS g L m s) = g.base ⁻¹' nonvanishingLocus _ s := by
  unfold resAlong
  exact (Stacks.Ample.nonvanishingLocus_congr
    ((Scheme.Modules.pullbackComp g ιS).app (tensorPowModule X L m))
    (pullbackGlobalSections g _ s)).trans
    (Stacks.NonvanishingPullback.preimage_nonvanishingLocus_pullbackGlobalSections g _ s).symm

open KLOS.Link.Lift in
/-- **Gluing on the scheme-theoretic union of two closed subschemes** `A, B → X` (ideal
`ker ι₁ ⊓ ker ι₂`): sections of `L^m` along `ι₁` and `ι₂` that agree on `A ×_X B` glue. -/
theorem exists_glue_closed (L : X.Modules) [IsInvertibleModule X L] {A B : Scheme.{u}}
    (ι₁ : A ⟶ X) (ι₂ : B ⟶ X) [IsClosedImmersion ι₁] [IsClosedImmersion ι₂] :
    ∃ (U : Scheme.{u}) (ι : U ⟶ X) (_ : IsClosedImmersion ι) (j₁ : A ⟶ U) (j₂ : B ⟶ U)
      (e₁ : j₁ ≫ ι = ι₁) (e₂ : j₂ ≫ ι = ι₂),
      Set.range ι = Set.range ι₁ ∪ Set.range ι₂ ∧
      ∀ (m : ℕ) (τ₁ : SecAlong ι₁ L m) (τ₂ : SecAlong ι₂ L m),
        resAlong ι₁ (Limits.pullback.fst ι₁ ι₂) L m τ₁ =
          (congrArg (fun ι => SecAlong ι L m) Limits.pullback.condition.symm).mp
            (resAlong ι₂ (Limits.pullback.snd ι₁ ι₂) L m τ₂) →
        ∃ τ : SecAlong ι L m,
          (congrArg (fun ι => SecAlong ι L m) e₁).mp (resAlong ι j₁ L m τ) = τ₁ ∧
          (congrArg (fun ι => SecAlong ι L m) e₂).mp (resAlong ι j₂ L m τ) = τ₂ := by
  classical
  set I₁ := ι₁.ker with hI₁
  set I₂ := ι₂.ker with hI₂
  set K : X.IdealSheafData := I₁ ⊓ I₂ with hKdef
  let e_A : A ≅ I₁.subscheme := asIso ι₁.toImage
  let e_B : B ≅ I₂.subscheme := asIso ι₂.toImage
  have he_A : e_A.hom ≫ I₁.subschemeι = ι₁ := Scheme.Hom.toImage_imageι ι₁
  have he_B : e_B.hom ≫ I₂.subschemeι = ι₂ := Scheme.Hom.toImage_imageι ι₂
  let j₁ : A ⟶ K.subscheme := e_A.hom ≫ Scheme.IdealSheafData.inclusion (inf_le_left : K ≤ I₁)
  let j₂ : B ⟶ K.subscheme := e_B.hom ≫ Scheme.IdealSheafData.inclusion (inf_le_right : K ≤ I₂)
  have e₁ : j₁ ≫ K.subschemeι = ι₁ := by
    simp only [j₁, Category.assoc, Scheme.IdealSheafData.inclusion_subschemeι, he_A]
  have e₂ : j₂ ≫ K.subschemeι = ι₂ := by
    simp only [j₂, Category.assoc, Scheme.IdealSheafData.inclusion_subschemeι, he_B]
  have hK : K.subschemeι.ker = ι₁.ker ⊓ ι₂.ker := Scheme.IdealSheafData.ker_subschemeι K
  haveI : IsClosedImmersion j₁ := inferInstance
  haveI : IsClosedImmersion j₂ := inferInstance
  have hker : j₁.ker ⊓ j₂.ker = ⊥ :=
    ker_inf_ker_eq_bot_of_union ι₁ ι₂ K.subschemeι j₁ j₂ e₁ e₂ hK
  have hP : IsPullback (Limits.pullback.fst ι₁ ι₂) (Limits.pullback.snd ι₁ ι₂) j₁ j₂ := by
    refine GU.isPullback_of_mono K.subschemeι ?_
    rw [e₁, e₂]
    exact IsPullback.of_hasPullback ι₁ ι₂
  refine ⟨K.subscheme, K.subschemeι, inferInstance, j₁, j₂, e₁, e₂, ?_, ?_⟩
  · rw [Scheme.IdealSheafData.range_subschemeι, hKdef]
    show ((I₁ ⊓ I₂).support : Set X) = _
    rw [Stacks.IdealSheafData.support_inf]
    simp only [TopologicalSpace.Closeds.coe_sup]
    rw [Stacks.AffineClosedUnion.support_ker_eq_range ι₁, Stacks.AffineClosedUnion.support_ker_eq_range ι₂]
  · intro m τ₁ τ₂ hag
    have H := GU.isPullback_glue (tensorPowModule X L m) K.subschemeι j₁ j₂
      (Limits.pullback.fst ι₁ ι₂) (Limits.pullback.snd ι₁ ι₂) hP hker e₁ e₂ rfl
      Limits.pullback.condition.symm
    have H' := ((H.map (Scheme.Modules.toPresheaf X)).app (Opposite.op ⊤)).map
      (forget AddCommGrpCat)
    have hab : (GU.tR (tensorPowModule X L m) (Limits.pullback.fst ι₁ ι₂) ι₁ rfl).app ⊤ τ₁ =
        (GU.tR (tensorPowModule X L m) (Limits.pullback.snd ι₁ ι₂) ι₂
          Limits.pullback.condition.symm).app ⊤ τ₂ := by
      rw [GU.tR_app_top, GU.tR_app_top]
      exact hag
    obtain ⟨c, hc₁, hc₂⟩ := CategoryTheory.Limits.Types.exists_of_isPullback H' τ₁ τ₂ hab
    refine ⟨c, ?_, ?_⟩
    · refine Eq.trans ?_ hc₁
      exact (GU.tR_app_top L m j₁ K.subschemeι e₁ c).symm
    · refine Eq.trans ?_ hc₂
      exact (GU.tR_app_top L m j₂ K.subschemeι e₂ c).symm

end KLOS.Link.SLE

end
