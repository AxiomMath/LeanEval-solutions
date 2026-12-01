module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.ExtendCodim
public import StacksFrontier.AlgebraicGeometry.Morphisms.SpreadingOutFinitePresentation

set_option maxSynthPendingDepth 3

/-!
# Weil's extension theorem: spreading out a map from the local ring of a point

Let `T` be an integral scheme, `T₀ ⊆ T` a nonempty open subscheme and `Φ₀ : T₀ ⟶ Y` an `S`-morphism
to a separated, locally finitely presented `S`-scheme.  If the generic point map
`Spec 𝒪_{T,ξ} ⟶ T₀ ⟶ Y` extends to `Spec 𝒪_{T,w} ⟶ Y`, then `Φ₀` extends over a neighbourhood
of `w` (and conversely).
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace KLOS.AV

variable {S T Y : Scheme.{u}} (pT : T ⟶ S) (pY : Y ⟶ S) [IsIntegral T]

theorem weil_genericPoint_mem (T₀ : T.Opens) (h : (T₀ : Set T).Nonempty) :
    genericPoint T ∈ T₀ :=
  (genericPoint_spec T).mem_open_set_iff T₀.2 |>.mpr (by simpa using h)

/-- The generic point map `Spec 𝒪_{T,ξ} ⟶ T₀ ⟶ Y` of a morphism `Φ₀ : T₀ ⟶ Y`. -/
noncomputable def genMap (T₀ : T.Opens) (hT₀ : (T₀ : Set T).Nonempty) (Φ₀ : (T₀ : Scheme.{u}) ⟶ Y) :
    Spec (T.presheaf.stalk (genericPoint T)) ⟶ Y :=
  T₀.fromSpecStalkOfMem (genericPoint T) (weil_genericPoint_mem T₀ hT₀) ≫ Φ₀

theorem exists_extension_of_lift [LocallyOfFinitePresentation pY] [IsSeparated pY]
    (T₀ : T.Opens) (hT₀ : (T₀ : Set T).Nonempty) (Φ₀ : (T₀ : Scheme.{u}) ⟶ Y) (hΦ₀ : Φ₀ ≫ pY = T₀.ι ≫ pT)
    (w : T) (t : Spec (T.presheaf.stalk w) ⟶ Y) (ht : t ≫ pY = T.fromSpecStalk w ≫ pT)
    (hgen : Spec.map (T.presheaf.stalkSpecializes (genericPoint_specializes w)) ≫ t =
      genMap T₀ hT₀ Φ₀) :
    ∃ (N : T.Opens) (_ : w ∈ N) (Ψ : (N : Scheme.{u}) ⟶ Y), Ψ ≫ pY = N.ι ≫ pT ∧
      T.homOfLE (inf_le_left : N ⊓ T₀ ≤ N) ≫ Ψ = T.homOfLE (inf_le_right : N ⊓ T₀ ≤ T₀) ≫ Φ₀ := by
  obtain ⟨N, hwN, g, hg, hgb⟩ := spread_out_of_locallyOfFinitePresentation' pT pY t ht
  refine ⟨N, hwN, g, hgb, ?_⟩
  have hξ₀ := weil_genericPoint_mem T₀ hT₀
  have hξN : genericPoint T ∈ N :=
    (genericPoint_spec T).mem_open_set_iff N.2 |>.mpr ⟨w, Set.mem_univ _, hwN⟩
  have hξ : genericPoint T ∈ N ⊓ T₀ := ⟨hξN, hξ₀⟩
  have : IsReduced ((N ⊓ T₀ : T.Opens) : Scheme.{u}) := inferInstance
  have hdom : IsDominant ((N ⊓ T₀).fromSpecStalkOfMem _ hξ) := by
    have : IsDominant ((N ⊓ T₀).fromSpecStalkOfMem _ hξ ≫ (N ⊓ T₀).ι) := by
      rw [Scheme.Opens.fromSpecStalkOfMem_ι]
      rw [isDominant_iff]
      have hmem : genericPoint T ∈ Set.range (T.fromSpecStalk (genericPoint T)) :=
        ⟨IsLocalRing.closedPoint _, by simp⟩
      exact (dense_iff_closure_eq.mpr (genericPoint_spec T)).mono (Set.singleton_subset_iff.mpr hmem)
    exact IsDominant.of_comp_of_isOpenImmersion _ (N ⊓ T₀).ι
  refine ext_of_isDominant_of_isSeparated pY ?_ ((N ⊓ T₀).fromSpecStalkOfMem _ hξ) ?_
  · rw [Category.assoc, Category.assoc, hgb, hΦ₀, ← Category.assoc, ← Category.assoc,
      Scheme.homOfLE_ι, Scheme.homOfLE_ι]
  · have h1 : (N ⊓ T₀).fromSpecStalkOfMem _ hξ ≫ T.homOfLE (inf_le_left : N ⊓ T₀ ≤ N) =
        Spec.map (T.presheaf.stalkSpecializes (genericPoint_specializes w)) ≫
          N.fromSpecStalkOfMem w hwN := by
      rw [← cancel_mono N.ι]
      simp [Scheme.SpecMap_stalkSpecializes_fromSpecStalk_assoc]
    have h2 : (N ⊓ T₀).fromSpecStalkOfMem _ hξ ≫ T.homOfLE (inf_le_right : N ⊓ T₀ ≤ T₀) =
        T₀.fromSpecStalkOfMem _ hξ₀ := by
      rw [← cancel_mono T₀.ι]
      simp
    rw [← Category.assoc, ← Category.assoc, h1, h2, Category.assoc, ← hg, hgen]
    rfl

theorem lift_of_extension
    (T₀ : T.Opens) (hT₀ : (T₀ : Set T).Nonempty) (Φ₀ : (T₀ : Scheme.{u}) ⟶ Y)
    (hΦ₀ : Φ₀ ≫ pY = T₀.ι ≫ pT)
    (v : T) (N : T.Opens) (hv : v ∈ N) (Ψ : (N : Scheme.{u}) ⟶ Y) (hΨ : Ψ ≫ pY = N.ι ≫ pT)
    (hag : T.homOfLE (inf_le_left : N ⊓ T₀ ≤ N) ≫ Ψ = T.homOfLE (inf_le_right : N ⊓ T₀ ≤ T₀) ≫ Φ₀) :
    ∃ t : Spec (T.presheaf.stalk v) ⟶ Y, t ≫ pY = T.fromSpecStalk v ≫ pT ∧
      Spec.map (T.presheaf.stalkSpecializes (genericPoint_specializes v)) ≫ t =
        genMap T₀ hT₀ Φ₀ := by
  have hξ₀ := weil_genericPoint_mem T₀ hT₀
  have hξN : genericPoint T ∈ N :=
    (genericPoint_spec T).mem_open_set_iff N.2 |>.mpr ⟨v, Set.mem_univ _, hv⟩
  have hξ : genericPoint T ∈ N ⊓ T₀ := ⟨hξN, hξ₀⟩
  refine ⟨N.fromSpecStalkOfMem v hv ≫ Ψ, ?_, ?_⟩
  · rw [Category.assoc, hΨ, ← Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι]
  · have h1 : (N ⊓ T₀).fromSpecStalkOfMem _ hξ ≫ T.homOfLE (inf_le_left : N ⊓ T₀ ≤ N) =
        Spec.map (T.presheaf.stalkSpecializes (genericPoint_specializes v)) ≫
          N.fromSpecStalkOfMem v hv := by
      rw [← cancel_mono N.ι]
      simp [Scheme.SpecMap_stalkSpecializes_fromSpecStalk_assoc]
    have h2 : (N ⊓ T₀).fromSpecStalkOfMem _ hξ ≫ T.homOfLE (inf_le_right : N ⊓ T₀ ≤ T₀) =
        T₀.fromSpecStalkOfMem _ hξ₀ := by
      rw [← cancel_mono T₀.ι]
      simp
    rw [← Category.assoc, ← h1, Category.assoc, hag, ← Category.assoc, h2]
    rfl

end KLOS.AV

end
