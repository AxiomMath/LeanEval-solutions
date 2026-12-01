module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.Koszul.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.Koszul.Geometry
public import StacksFrontier.AlgebraicGeometry.Curves.GeometricallyReducedCohenMacaulay

set_option maxSynthPendingDepth 3

/-!
# The base scheme `B = Z(f) ×_X Z(g)` of a pair of sections

* `KLOS.KoszulBase.exists_mem_irreducibleComponents_of_isComponentIn` : for a topological embedding `φ : B → Y` with image `A`, the
  irreducible components of the subset `A` are images of the irreducible components of `B`.
* `KLOS.KoszulBase.map_comap_subschemeι` : `(I.comap ι_J).map ι_J = I ⊔ J` (after
  `map_comap_closedImmersion` of `StacksDraft/AlgebraicGeometry/Chow/ExteriorProductAssociativity`).
* `KLOS.SheafModel.isReduced_base` : the base scheme of a good pair is reduced.
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry KLOS.LeanEvalDefs
open Topology

universe u

namespace KLOS

namespace KoszulBase

section Topology

variable {B Y : Type*} [TopologicalSpace B] [TopologicalSpace Y]

/-- The preimage of an irreducible subset of the image of an embedding is irreducible. -/
theorem isIrreducible_preimage_of_isEmbedding {φ : B → Y} (hφ : IsEmbedding φ) {W : Set Y}
    (hW : IsIrreducible W) (hWA : W ⊆ Set.range φ) : IsIrreducible (φ ⁻¹' W) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨w, hw⟩ := hW.nonempty
    obtain ⟨b, rfl⟩ := hWA hw
    exact ⟨b, hw⟩
  · intro u v hu hv ⟨a, haW, hau⟩ ⟨b, hbW, hbv⟩
    obtain ⟨u', hu', rfl⟩ := hφ.isInducing.isOpen_iff.1 hu
    obtain ⟨v', hv', rfl⟩ := hφ.isInducing.isOpen_iff.1 hv
    obtain ⟨w, hwW, hwu, hwv⟩ := hW.2 u' v' hu' hv' ⟨φ a, haW, hau⟩ ⟨φ b, hbW, hbv⟩
    obtain ⟨c, rfl⟩ := hWA hwW
    exact ⟨c, hwW, hwu, hwv⟩

/-- For an embedding `φ : B → Y` with image `A`, an irreducible component of the subset `A` is
the image of an irreducible component of `B`. -/
theorem exists_mem_irreducibleComponents_of_isComponentIn {φ : B → Y} (hφ : IsEmbedding φ)
    {W : Set Y} (hW : IsComponentIn (Set.range φ) W) :
    ∃ Z ∈ irreducibleComponents B, φ '' Z = W := by
  have hirr := isIrreducible_preimage_of_isEmbedding hφ hW.1.1 hW.1.2
  have himg : φ '' (φ ⁻¹' W) = W := Set.image_preimage_eq_of_subset hW.1.2
  refine ⟨φ ⁻¹' W, ⟨hirr, fun Z' hZ' hle => ?_⟩, himg⟩
  have h1 : IsIrreducible (φ '' Z') := hZ'.image φ hφ.continuous.continuousOn
  have h2 : W ⊆ φ '' Z' := himg ▸ Set.image_mono hle
  have h3 := hW.2 ⟨h1, Set.image_subset_range φ Z'⟩ h2
  intro z hz
  exact h3 ⟨z, hz, rfl⟩

/-- An embedding restricts to a homeomorphism of a subset onto its image, so the dimensions
agree. -/
theorem topologicalKrullDim_image_of_isEmbedding {φ : B → Y} (hφ : IsEmbedding φ) (Z : Set B) :
    topologicalKrullDim (φ '' Z) = topologicalKrullDim Z := by
  refine (IsHomeomorph.topologicalKrullDim_eq ((Set.mapsTo_image φ Z).restrict φ Z (φ '' Z))
    ?_).symm
  rw [isHomeomorph_iff_isEmbedding_surjective]
  refine ⟨hφ.restrict _, ?_⟩
  rintro ⟨_, z, hz, rfl⟩
  exact ⟨⟨z, hz⟩, rfl⟩

/-- A homeomorphism carries irreducible components to irreducible components (as the private
lemma of `StacksDraft/AlgebraicGeometry/Chow/Codimension/NormalCase.lean`). -/
theorem image_mem_irreducibleComponents_of_homeomorph (e : B ≃ₜ Y) {Z : Set B}
    (hZ : Z ∈ irreducibleComponents B) : e '' Z ∈ irreducibleComponents Y := by
  convert preimage_mem_irreducibleComponents hZ e.symm.isOpenEmbedding ?_ using 1
  · exact e.image_eq_preimage_symm Z
  · simpa using hZ.1.nonempty

end Topology

/-- Pulling an ideal sheaf back along the closed immersion of `J` and pushing it forward again
gives `I ⊔ J`. Adapted from the private `map_comap_closedImmersion` of
`StacksDraft/AlgebraicGeometry/Chow/ExteriorProductAssociativity.lean` (AxiomMath/stacks-project,
commit `a0aea8b`, Apache 2.0). -/
theorem map_comap_closedImmersion {X Y : Scheme.{u}} (j : Y ⟶ X)
    [IsClosedImmersion j] (I : X.IdealSheafData) : (I.comap j).map j = I ⊔ j.ker := by
  refine le_antisymm ?_ (sup_le (I.le_map_comap j) ?_)
  · have ha : IsClosedImmersion.lift j (I ⊔ j.ker).subschemeι
        (by simpa only [Scheme.IdealSheafData.ker_subschemeι] using
          (le_sup_right : j.ker ≤ I ⊔ j.ker)) ≫ j = (I ⊔ j.ker).subschemeι :=
      IsClosedImmersion.lift_fac _ _ _
    have hb : Scheme.IdealSheafData.inclusion (show I ≤ I ⊔ j.ker from le_sup_left) ≫
        I.subschemeι = (I ⊔ j.ker).subschemeι := by simp
    rw [Scheme.IdealSheafData.comap, Scheme.IdealSheafData.map_ker,
      ← (I ⊔ j.ker).ker_subschemeι,
      ← show pullback.lift _ _ (ha.trans hb.symm) ≫ (pullback.fst j I.subschemeι ≫ j) =
          (I ⊔ j.ker).subschemeι by simp only [pullback.lift_fst_assoc, ha]]
    exact Scheme.Hom.le_ker_comp _ _
  · rw [← Scheme.IdealSheafData.map_bot j]
    exact Scheme.IdealSheafData.map_mono j bot_le

/-- `(I.comap ι_J).map ι_J = I ⊔ J`. -/
theorem map_comap_subschemeι {X : Scheme.{u}} (I J : X.IdealSheafData) :
    (I.comap J.subschemeι).map J.subschemeι = I ⊔ J := by
  rw [map_comap_closedImmersion, Scheme.IdealSheafData.ker_subschemeι]

/-- The subscheme of `V` is isomorphic to that of its image under a closed immersion. -/
def subschemeMapIso {X Y : Scheme.{u}} (p : X ⟶ Y) [IsClosedImmersion p]
    (V : X.IdealSheafData) : V.subscheme ≅ (V.map p).subscheme :=
  show V.subscheme ≅ (V.subschemeι ≫ p).image from asIso (V.subschemeι ≫ p).toImage

/-- The subscheme `V(I ⊔ J)` is the fibre product `V(J) ×_X V(I)`. -/
def subschemeSupIso {X : Scheme.{u}} (I J : X.IdealSheafData) :
    (I ⊔ J).subscheme ≅ pullback J.subschemeι I.subschemeι :=
  eqToIso (by rw [map_comap_subschemeι]) ≪≫ (subschemeMapIso J.subschemeι _).symm ≪≫
    I.comapIso J.subschemeι

end KoszulBase

open KoszulBase

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
variable {κ : Type u} [Field κ] [Algebra κ X.functionField] {S : KStr X κ} {E : Div X}

/-- The base scheme of a good pair is reduced (it is geometrically reduced over `κ`). -/
theorem SheafModel.isReduced_base (Mo : SheafModel S E) {f g : L κ E}
    (hfg : Mo.IsGoodPair f g) : IsReduced (Mo.base f g) :=
  haveI := hfg.2.1
  isReduced_of_geometricallyReduced (Mo.baseToSpec f g)

/-- The inverse image `Z(f) ∩ Z(g) ⊂ Z(g)` of `Z(f)` is reduced. -/
theorem SheafModel.isReduced_comap (Mo : SheafModel S E) {f g : L κ E}
    (hfg : Mo.IsGoodPair f g) :
    IsReduced ((zeroScheme X Mo.M (Mo.e f)).comap (Mo.zeroι g)).subscheme := by
  haveI : IsReduced (pullback (zeroScheme X Mo.M (Mo.e f)).subschemeι (Mo.zeroι g)) :=
    Mo.isReduced_base hfg
  exact isReduced_of_isOpenImmersion
    (((zeroScheme X Mo.M (Mo.e f)).comapIso (Mo.zeroι g)).hom ≫ (pullbackSymmetry _ _).hom)

/-- The structure map `B ⟶ X` of the base scheme. -/
def SheafModel.baseι (Mo : SheafModel S E) (f g : L κ E) : Mo.base f g ⟶ X :=
  pullback.fst _ _ ≫ (zeroScheme X Mo.M (Mo.e f)).subschemeι

instance SheafModel.isClosedImmersion_baseι (Mo : SheafModel S E) (f g : L κ E) :
    IsClosedImmersion (Mo.baseι f g) := by
  haveI : IsClosedImmersion (pullback.fst (zeroScheme X Mo.M (Mo.e f)).subschemeι
      (zeroScheme X Mo.M (Mo.e g)).subschemeι) :=
    inferInstance
  exact @IsClosedImmersion.comp _ _ _ _ _ this inferInstance

theorem SheafModel.range_baseι (Mo : SheafModel S E) (f g : L κ E) :
    Set.range (Mo.baseι f g) = Mo.baseSupport f g := by
  have := Scheme.Pullback.range_fst_comp (zeroScheme X Mo.M (Mo.e f)).subschemeι
    (zeroScheme X Mo.M (Mo.e g)).subschemeι
  rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.range_subschemeι] at this
  exact this

end KLOS

end
