module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.GraphExistDefs

set_option maxSynthPendingDepth 3


/-!
# Ji S0: the graph normalisation is an isomorphism over U
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace KLOS.Ji.Abstract

variable {k : Type u} [Field k] {X P : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {g : P ⟶ Spec (.of k)} {U : X.Opens} {φ : (U : Scheme.{u}) ⟶ P}

/-- Generic form: a separated morphism from a reduced scheme which has a dominant lift of `U.ι`
is an isomorphism over `U`, with inverse the lift. -/
lemma isIso_restrict_of_lift {X' Y : Scheme.{u}} (p : X' ⟶ Y) [IsSeparated p] [IsReduced X']
    (V : Y.Opens) (t : (V : Scheme.{u}) ⟶ X') [IsDominant t] (ht : t ≫ p = V.ι) :
    ∃ t' : (V : Scheme.{u}) ⟶ (p ⁻¹ᵁ V : X'.Opens),
      t' ≫ (p ⁻¹ᵁ V).ι = t ∧ t' ≫ (p ∣_ V) = 𝟙 _ ∧ IsIso (p ∣_ V) := by
  have hrange : Set.range t ⊆ Set.range (p ⁻¹ᵁ V).ι := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    show p (t x) ∈ V
    have : p (t x) = V.ι x := by rw [← ht]; rfl
    rw [this]; exact x.2
  let t' : (V : Scheme.{u}) ⟶ (p ⁻¹ᵁ V : X'.Opens) := IsOpenImmersion.lift (p ⁻¹ᵁ V).ι t hrange
  have ht' : t' ≫ (p ⁻¹ᵁ V).ι = t := IsOpenImmersion.lift_fac _ _ _
  have hid : t' ≫ (p ∣_ V) = 𝟙 _ := by
    rw [← cancel_mono V.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, ht', ht]
    simp
  have hci : IsClosedImmersion t' := by
    have : IsClosedImmersion (t' ≫ (p ∣_ V)) := by rw [hid]; infer_instance
    exact IsClosedImmersion.of_comp t' (p ∣_ V)
  have hsurj : Surjective t' := by
    refine ⟨fun y => ?_⟩
    by_contra hy
    have hclosed : IsClosed (Set.range t') := t'.isClosedEmbedding.isClosed_range
    have hopen : IsOpen ((p ⁻¹ᵁ V).ι '' (Set.range t')ᶜ) :=
      (p ⁻¹ᵁ V).ι.isOpenEmbedding.isOpenMap _ hclosed.isOpen_compl
    have hne : ((p ⁻¹ᵁ V).ι '' (Set.range t')ᶜ).Nonempty := ⟨_, y, hy, rfl⟩
    obtain ⟨_, ⟨z, hz, rfl⟩, ⟨w, hw⟩⟩ := (Scheme.Hom.denseRange t).inter_open_nonempty _ hopen hne
    rw [← ht'] at hw
    have := (p ⁻¹ᵁ V).ι.isOpenEmbedding.injective hw
    exact hz ⟨w, this⟩
  have := isIso_of_isClosedImmersion_of_surjective t'
  have : IsIso (t' ≫ (p ∣_ V)) := by rw [hid]; infer_instance
  exact ⟨t', ht', hid, IsIso.of_isIso_comp_left t' _⟩

lemma graphNorm_exists [IsProper f] [IsProper g] (hφ : U.ι ≫ f = φ ≫ g)
    [IsIntegral (U : Scheme.{u})] :
    ∃ t' : (U : Scheme.{u}) ⟶ (graphNormP hφ ⁻¹ᵁ U : (graphNorm hφ).Opens),
      t' ≫ (graphNormP hφ ⁻¹ᵁ U).ι = (graphHom hφ).toNormalization ∧
      t' ≫ (graphNormP hφ ∣_ U) = 𝟙 _ ∧ IsIso (graphNormP hφ ∣_ U) := by
  have : IsReduced (graphNorm hφ) := inferInstanceAs (IsReduced (graphHom hφ).normalization)
  have : IsSeparated (graphNormP hφ) := by
    unfold graphNormP
    have : IsAffineHom (graphHom hφ).fromNormalization := inferInstance
    have : IsSeparated (graphHom hφ).fromNormalization := IsSeparated.of_isAffineHom _
    have : IsSeparated (pullback.fst f g) := inferInstance
    exact MorphismProperty.comp_mem _ _ _ ‹_› ‹_›
  have : QuasiCompact (graphHom hφ) := inferInstance
  have : QuasiSeparated (graphHom hφ) := inferInstance
  have : IsDominant (graphHom hφ).toNormalization := by
    infer_instance
  refine @isIso_restrict_of_lift _ _ (graphNormP hφ) _ _ U (graphHom hφ).toNormalization this ?_
  unfold graphNormP
  erw [← Category.assoc, (graphHom hφ).toNormalization_fromNormalization]
  exact pullback.lift_fst _ _ _

/-- Over `U`, `p : X' ⟶ X` is an isomorphism.  (`h_U : U ⟶ W_U = fst⁻¹ U` is a section of the
separated `fst ∣_ U`, hence a closed immersion; `toNormalization`-restricted `t' : U ⟶ p⁻¹ U` is a
closed immersion since `fromNormalization` is affine (separated), dominant, into a reduced scheme,
hence an iso.) -/
theorem isIso_graphNormP_restrict [IsProper f] [IsProper g] (hφ : U.ι ≫ f = φ ≫ g)
    [IsIntegral (U : Scheme.{u})] : IsIso (graphNormP hφ ∣_ U) :=
  (graphNorm_exists hφ).choose_spec.2.2

/-- Compatibility: over `U`, `q` is `φ`. -/
theorem graphNorm_compat [IsProper f] [IsProper g] (hφ : U.ι ≫ f = φ ≫ g)
    [IsIntegral (U : Scheme.{u})] :
    haveI := isIso_graphNormP_restrict hφ
    inv (graphNormP hφ ∣_ U) ≫ (graphNormP hφ ⁻¹ᵁ U).ι ≫ graphNormQ hφ = φ := by
  obtain ⟨t', ht1, ht2, hiso⟩ := graphNorm_exists hφ
  have hinv : inv (graphNormP hφ ∣_ U) = t' := by
    rw [eq_comm, ← cancel_mono (graphNormP hφ ∣_ U)]
    simp [ht2]
  rw [hinv, ← Category.assoc, ht1]
  unfold graphNormQ
  erw [← Category.assoc, (graphHom hφ).toNormalization_fromNormalization]
  exact pullback.lift_snd _ _ _

end KLOS.Ji.Abstract

end
