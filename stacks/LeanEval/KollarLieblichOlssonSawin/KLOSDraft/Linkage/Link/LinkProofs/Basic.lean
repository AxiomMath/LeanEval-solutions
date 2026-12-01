module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.External
public import StacksFrontier.AlgebraicGeometry.Chow.GysinConstruction.IntegralComponent

set_option maxSynthPendingDepth 3

/-!
# Basic facts on the reduced subschemes `redSub Z` and the intersection `interSch Z W`
(helper file of `Link/Nodes.lean`, cluster L-link)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Link.LP

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}

instance isClosedImmersion_redSubι (Z : Set X) : IsClosedImmersion (redSubι Z) := by
  exact inferInstanceAs (IsClosedImmersion (redIdeal Z).subschemeι)

theorem range_redSubι' (Z : Set X) : Set.range (redSubι Z) = closure Z := by
  show Set.range (redIdeal Z).subschemeι = closure Z
  rw [Scheme.IdealSheafData.range_subschemeι]
  simp [redIdeal, Scheme.IdealSheafData.coe_support_vanishingIdeal]

theorem range_redSubι {Z : Set X} (hZ : IsClosed Z) : Set.range (redSubι Z) = Z := by
  rw [range_redSubι', hZ.closure_eq]

theorem redSub_isIntegral {Z : Set X} (hZ : IsClosed Z ∧ IsIrreducible Z) :
    IsIntegral (redSub Z) := by
  have : IrreducibleSpace (redSub Z) :=
    Stacks.Chow.irreducibleSpace_subscheme_of_isIrreducible (redIdeal Z) (by
      unfold redIdeal
      simp [Scheme.IdealSheafData.coe_support_vanishingIdeal, hZ.1.closure_eq, hZ.2])
  have : IsReduced (redSub Z) := by
    unfold redSub redIdeal; infer_instance
  exact isIntegral_of_irreducibleSpace_of_isReduced _

instance isClosedImmersion_ιT (Z W : Set X) : IsClosedImmersion (ιT Z W) := by
  have : IsClosedImmersion (Limits.pullback.fst (redSubι Z) (redSubι W)) :=
    inferInstance
  unfold ιT
  exact @IsClosedImmersion.comp _ _ _ _ _ this (isClosedImmersion_redSubι Z)

theorem range_ιT {Z W : Set X} (hZ : IsClosed Z) (hW : IsClosed W) :
    Set.range (ιT Z W) = Z ∩ W := by
  unfold ιT interSch
  rw [Scheme.Pullback.range_fst_comp, range_redSubι hZ, range_redSubι hW]

theorem range_ιT' (Z W : Set X) : Set.range (ιT Z W) = closure Z ∩ closure W := by
  unfold ιT interSch
  rw [Scheme.Pullback.range_fst_comp, range_redSubι', range_redSubι']

theorem inter_subset_range_ιT (Z W : Set X) : Z ∩ W ⊆ Set.range (ιT Z W) := by
  rw [range_ιT']
  exact Set.inter_subset_inter subset_closure subset_closure

theorem topologicalKrullDim_interSch {Z W : Set X} (hZ : IsClosed Z) (hW : IsClosed W) :
    topologicalKrullDim (interSch Z W) = topologicalKrullDim (Z ∩ W : Set X) := by
  have e := (ιT Z W).isClosedEmbedding.isEmbedding.toHomeomorph
  rw [IsHomeomorph.topologicalKrullDim_eq _ e.isHomeomorph]
  rw [← range_ιT hZ hW]

theorem isLocallyArtinian_interSch [IsLocallyNoetherian X] {Z W : Set X} (hZ : IsClosed Z)
    (hW : IsClosed W) (hdim : topologicalKrullDim (Z ∩ W : Set X) = (0 : ℕ)) :
    IsLocallyArtinian (interSch Z W) := by
  have : IsLocallyNoetherian (interSch Z W) :=
    LocallyOfFiniteType.isLocallyNoetherian (ιT Z W)
  apply IsLocallyArtinian.of_topologicalKrullDim_le_zero
  rw [topologicalKrullDim_interSch hZ hW, hdim]
  simp

theorem isFinite_interSch [IsLocallyNoetherian X] [IsProper f] {Z W : Set X} (hZ : IsClosed Z)
    (hW : IsClosed W) (hdim : topologicalKrullDim (Z ∩ W : Set X) = (0 : ℕ)) :
    IsFinite (ιT Z W ≫ f) := by
  have := isLocallyArtinian_interSch (X := X) hZ hW hdim
  have : IsProper (ιT Z W ≫ f) := inferInstance
  have : LocallyQuasiFinite (ιT Z W ≫ f) := by
    rw [locallyQuasiFinite_iff_isDiscrete_preimage_singleton]
    intro x
    exact DiscreteTopology.isDiscrete
  exact IsFinite.of_isProper_of_locallyQuasiFinite _

instance isReduced_redSub (Z : Set X) : IsReduced (redSub Z) := by
  unfold redSub redIdeal; infer_instance

instance isLocallyNoetherian_redSub [IsLocallyNoetherian X] (Z : Set X) :
    IsLocallyNoetherian (redSub Z) :=
  LocallyOfFiniteType.isLocallyNoetherian (redSubι Z)

instance compactSpace_redSub [CompactSpace X] (Z : Set X) : CompactSpace (redSub Z) :=
  (redSubι Z).isClosedEmbedding.compactSpace

theorem compactSpace_of_isProper [IsProper f] : CompactSpace X :=
  QuasiCompact.compactSpace_of_compactSpace f

theorem finite_interSch [IsLocallyNoetherian X] [IsProper f] {Z W : Set X} (hZ : IsClosed Z)
    (hW : IsClosed W) (hdim : topologicalKrullDim (Z ∩ W : Set X) = (0 : ℕ)) :
    Finite (interSch Z W) := by
  haveI := isLocallyArtinian_interSch (X := X) hZ hW hdim
  haveI : CompactSpace X := compactSpace_of_isProper (f := f)
  haveI : CompactSpace (interSch Z W) := (ιT Z W).isClosedEmbedding.compactSpace
  haveI : IsArtinianScheme (interSch Z W) := {}
  infer_instance

theorem finite_inter [IsLocallyNoetherian X] [IsProper f] {Z W : Set X} (hZ : IsClosed Z)
    (hW : IsClosed W) (hdim : topologicalKrullDim (Z ∩ W : Set X) = (0 : ℕ)) :
    (Z ∩ W).Finite := by
  haveI := finite_interSch (f := f) hZ hW hdim
  rw [← range_ιT hZ hW]
  exact Set.finite_range _

theorem isClosed_singleton_inter [IsLocallyNoetherian X] [IsProper f] {Z W : Set X} (hZ : IsClosed Z) (hW : IsClosed W)
    (hdim : topologicalKrullDim (Z ∩ W : Set X) = (0 : ℕ)) : ∀ s ∈ Z ∩ W, IsClosed {s} := by
  intro s hs
  haveI := isLocallyArtinian_interSch (X := X) hZ hW hdim
  rw [← range_ιT hZ hW] at hs
  obtain ⟨x, rfl⟩ := hs
  have : IsClosed ({x} : Set (interSch Z W)) := isClosed_discrete _
  have := (ιT Z W).isClosedEmbedding.isClosedMap _ this
  simpa using this

/-- The algebra structures `gammaAlg` are compatible with pullback along `g`. -/
theorem appTop_algebraMap {k : Type u} [Field k] {T Y : Scheme.{u}} (g : T ⟶ Y)
    (fY : Y ⟶ Spec (.of k)) (fT : T ⟶ Spec (.of k)) (hg : g ≫ fY = fT) (a : k) :
    letI := gammaAlg fY
    letI := gammaAlg fT
    g.appTop.hom (algebraMap k Γ(Y, ⊤) a) = algebraMap k Γ(T, ⊤) a := by
  subst hg
  letI := gammaAlg fY
  letI := gammaAlg (g ≫ fY)
  change g.appTop.hom ((fY.appTop).hom ((Scheme.ΓSpecIso (.of k)).inv.hom a)) =
    (g ≫ fY).appTop.hom ((Scheme.ΓSpecIso (.of k)).inv.hom a)
  rw [Scheme.Hom.comp_appTop]
  rfl

theorem fst_comp_eq (Z W : Set X) :
    Limits.pullback.fst (redSubι Z) (redSubι W) ≫ redSubι Z = ιT Z W := rfl

end KLOS.Link.LP

end
