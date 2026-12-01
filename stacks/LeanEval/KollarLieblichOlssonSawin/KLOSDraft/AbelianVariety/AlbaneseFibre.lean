module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.AlbaneseNoMaps
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.AlbaneseFibreAux
public import StacksFrontier.AlgebraicGeometry.ProjectiveBundle.LocallyProjectiveSpace
public import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.AbelianVariety

set_option maxSynthPendingDepth 3

/-!
# A morphism to an abelian variety is constant on the fibres of a locally-projective-space map
(node AV-E3')
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.AV

/-- If `u : H ⟶ P` is Zariski-locally a projective space over `P`, `P` is a `k`-scheme and
`Φ : H ⟶ B` is a `k`-morphism to an abelian variety, then `Φ` is constant on the fibres of `u`. -/
theorem eq_of_isLocallyProjectiveSpace {k : Type u} [Field k] {H P : Scheme.{u}} (u : H ⟶ P)
    (m : ℕ) (hu : Stacks.ProjectiveBundle.IsLocallyProjectiveSpace u m)
    (sP : P ⟶ Spec (.of k)) (B : Over (Spec (.of k))) [GrpObj B] [IsCommMonObj B]
    [IsAbelianVariety k B] (Φ : H ⟶ B.left) (hΦ : Φ ≫ B.hom = u ≫ sP)
    (x x' : H) (h : u x = u x') : Φ x = Φ x' := by
  obtain ⟨V, hpV, e, he⟩ := hu (u x)
  have hpV' : u x' ∈ V := h ▸ hpV
  set p : P := u x with hp
  let fS : Spec (P.residueField p) ⟶ P := P.fromSpecResidueField p
  obtain ⟨φ, hφ⟩ := Functor.map_surjective Scheme.Spec (fS ≫ sP)
  let K : Type u := P.residueField p
  letI : Algebra k K := φ.unop.hom.toAlgebra
  let g : Spec (.of K) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k K))
  have hg : fS ≫ sP = g := hφ.symm
  have hrange : Set.range fS ⊆ Set.range V.ι := by
    rw [Scheme.range_fromSpecResidueField, Scheme.Opens.range_ι]
    simpa using hpV
  let fV : Spec (.of K) ⟶ V.toScheme := IsOpenImmersion.lift V.ι fS hrange
  have hfV : fV ≫ V.ι = fS := IsOpenImmersion.lift_fac _ _ _
  have key : ∀ y : H, u y = p → ∃ w : projectiveSpaceOver m (Spec (.of K)),
      (projectiveSpaceMap m fV ≫ e.inv ≫ (u ⁻¹ᵁ V).ι ≫ Φ) w = Φ y := by
    intro y hy
    have hyV : y ∈ u ⁻¹ᵁ V := by
      show u y ∈ V
      rw [hy]; exact hpV
    let y₀ : (u ⁻¹ᵁ V).toScheme := ⟨y, hyV⟩
    have hz : (projectiveSpaceOver m V.toScheme ↘ V.toScheme) (e.hom y₀) =
        fV (default : Spec (.of K)) := by
      apply V.ι.isOpenEmbedding.injective
      have h1 : V.ι ((projectiveSpaceOver m V.toScheme ↘ V.toScheme) (e.hom y₀)) = u y := by
        rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← Category.assoc, he,
          morphismRestrict_ι]
        rfl
      rw [h1, ← Scheme.Hom.comp_apply, hfV, hy]
      exact (Scheme.fromSpecResidueField_apply _ _).symm
    obtain ⟨w, hw, -⟩ := exists_preimage_projectiveSpaceMap m fV _ default hz
    refine ⟨w, ?_⟩
    show Φ ((u ⁻¹ᵁ V).ι (e.inv (projectiveSpaceMap m fV w))) = Φ y
    rw [hw]
    have : e.inv (e.hom y₀) = y₀ := by
      rw [← Scheme.Hom.comp_apply, e.hom_inv_id]; rfl
    rw [this]
    rfl
  obtain ⟨w, hw⟩ := key x rfl
  obtain ⟨w', hw'⟩ := key x' h.symm
  let B' := (Over.pullback g).obj B
  haveI : IsAbelianVariety K B' := isAbelianVariety_pullbackObj B
  haveI : IsCommMonObj B' := isCommMonObj_of_isProper_of_geometricallyIntegral B'
  set Gk : projectiveSpaceOver m (Spec (.of K)) ⟶ B.left :=
    projectiveSpaceMap m fV ≫ e.inv ≫ (u ⁻¹ᵁ V).ι ≫ Φ with hGk
  have hcond : Gk ≫ B.hom = (projectiveSpaceOver m (Spec (.of K)) ↘ Spec (.of K)) ≫ g := by
    rw [hGk, ← hg, ← hfV]
    simp only [Category.assoc, hΦ]
    have h3 : e.inv ≫ (u ⁻¹ᵁ V).ι ≫ u = (projectiveSpaceOver m V.toScheme ↘ V.toScheme) ≫ V.ι := by
      rw [← morphismRestrict_ι, ← he, Category.assoc, Iso.inv_hom_id_assoc]
    rw [reassoc_of% h3, projectiveSpaceMap_fst_assoc]
  let G : projectiveSpaceOver m (Spec (.of K)) ⟶ B'.left := pullback.lift Gk _ hcond
  have hG : G ≫ B'.hom = projectiveSpaceOver m (Spec (.of K)) ↘ Spec (.of K) :=
    pullback.lift_snd _ _ _
  have := eq_of_projectiveSpace_hom K B' m G hG w w'
  have h2 : ∀ w, Gk w = (G ≫ pullback.fst B.hom g) w := fun w => by
    rw [show G ≫ pullback.fst B.hom g = Gk from pullback.lift_fst _ _ _]
  rw [← hw, ← hw', h2, h2, Scheme.Hom.comp_apply, this, Scheme.Hom.comp_apply]
