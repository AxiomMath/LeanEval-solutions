module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GaloisInjective
public import StacksFrontier.AlgebraicGeometry.AmpleFibreNeighbourhood.NeighbourhoodAssembly
public import StacksFrontier.AlgebraicGeometry.Cube.SectionNeighbourhood
public import StacksFrontier.AlgebraicGeometry.Descent.EffectiveEpi.QuasicoherentSectionsEqualizer

set_option maxSynthPendingDepth 3

/-!
# A trivialization over `K'` is defined over a finite subextension (sections route)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Stacks.AlgebraicGeometry.SectionsBaseChange

universe u

namespace KLOS.Descent

theorem appLE_preimage_top {Y X S : Scheme.{u}} (g : Y ⟶ X) (k : Y ⟶ S)
    (e : g ⁻¹ᵁ (⊤ : X.Opens) ≤ k ⁻¹ᵁ (⊤ : S.Opens)) (b : Γ(S, ⊤)) :
    (k.appLE ⊤ (g ⁻¹ᵁ ⊤) e).hom b = (k.appTop).hom b := by
  rw [Scheme.Hom.appLE]
  have h1 : Y.presheaf.map (homOfLE e).op = 𝟙 _ := Y.presheaf.map_id _
  rw [h1]
  rfl

/-- Every global section of the pullback of a quasi-coherent module to `X_{K'}` is a finite sum
`∑ k^♯(bᵢ) • g^* mᵢ` with `bᵢ ∈ Γ(Spec K', ⊤)` and `mᵢ ∈ Γ(X, M)`. -/
theorem exists_list_rep_of_bijective {K K' : Type u} [Field K] [Field K'] [Algebra K K']
    {X Y : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of K)) (g : Y ⟶ X)
    (k : Y ⟶ Spec (CommRingCat.of K'))
    (H : IsPullback g k p (Spec.map (CommRingCat.ofHom (algebraMap K K'))))
    (M : X.Modules) [M.IsQuasicoherent]
    (hbij : Function.Bijective (sectionsBaseChangeMap H M ⊤))
    (t : Γ((Scheme.Modules.pullback g).obj M, ⊤)) :
    ∃ l : List (Γ(Spec (CommRingCat.of K'), ⊤) × Γ(M, ⊤)),
      t = (l.map fun bm => k.appTop bm.1 • pullbackGlobalSections g M bm.2).sum := by
  letI := baseAlgebra (Spec.map (CommRingCat.ofHom (algebraMap K K')))
  letI := baseModule p M ⊤
  letI := baseModule (g ≫ p) ((Scheme.Modules.pullback g).obj M) (g ⁻¹ᵁ ⊤)
  letI := baseModule k ((Scheme.Modules.pullback g).obj M) (g ⁻¹ᵁ ⊤)
  letI := baseTower H ((Scheme.Modules.pullback g).obj M) (g ⁻¹ᵁ ⊤)
  obtain ⟨z, rfl⟩ := hbij.2 t
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨[], by rw [map_zero]; rfl⟩
  | tmul b m =>
    refine ⟨[(b, m)], ?_⟩
    rw [sectionsBaseChangeMap_tmul H M ⊤ b m]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [SectionsEqualizer.pullbackGlobalSections_unit]
    have key : ∀ x : Γ((Scheme.Modules.pullback g).obj M, g ⁻¹ᵁ ⊤),
        (show Γ(Y, g ⁻¹ᵁ ⊤) from k.appTop.hom b) • x = b • x := fun x =>
      congrArg (· • x) (appLE_preimage_top g k (le_preimage_top k _) b).symm
    exact (key _).symm
  | add a b ha hb =>
    obtain ⟨l1, h1⟩ := ha
    obtain ⟨l2, h2⟩ := hb
    exact ⟨l1 ++ l2, by rw [map_add, h1, h2, List.map_append, List.sum_append]; rfl⟩

theorem spec_map_tower (K L K' : Type u) [Field K] [Field L] [Field K'] [Algebra K L]
    [Algebra L K'] [Algebra K K'] [IsScalarTower K L K'] :
    Spec.map (CommRingCat.ofHom (algebraMap L K')) ≫ Spec.map (CommRingCat.ofHom (algebraMap K L)) =
      Spec.map (CommRingCat.ofHom (algebraMap K K')) := by
  rw [← Spec.map_comp]
  congr 1
  ext x
  simp [IsScalarTower.algebraMap_apply K L K']

/-- Tower of base changes: `X_{K'} → X_L`, a base change of `Spec K' → Spec L`. -/
theorem exists_tower_map {K K' : Type u} (L : Type u) [Field K] [Field K'] [Field L]
    [Algebra K K'] [Algebra K L] [Algebra L K'] [IsScalarTower K L K']
    {X Y : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of K)) (g : Y ⟶ X)
    (k : Y ⟶ Spec (CommRingCat.of K'))
    (H : IsPullback g k p (Spec.map (CommRingCat.ofHom (algebraMap K K')))) :
    ∃ h : Y ⟶ pullback p (Spec.map (CommRingCat.ofHom (algebraMap K L))),
      h ≫ pullback.fst _ _ = g ∧
      h ≫ pullback.snd _ _ = k ≫ Spec.map (CommRingCat.ofHom (algebraMap L K')) ∧
      Surjective h ∧
      IsPullback h k (pullback.snd p (Spec.map (CommRingCat.ofHom (algebraMap K L))))
        (Spec.map (CommRingCat.ofHom (algebraMap L K'))) := by
  set q := Spec.map (CommRingCat.ofHom (algebraMap K L))
  set ι := Spec.map (CommRingCat.ofHom (algebraMap L K'))
  have hw : g ≫ p = (k ≫ ι) ≫ q := by
    rw [Category.assoc, spec_map_tower K L K']; exact H.w
  have hP : IsPullback (pullback.lift g (k ≫ ι) hw) k (pullback.snd p q) ι := by
    refine IsPullback.of_right (h₁₁ := pullback.lift g (k ≫ ι) hw) (h₁₂ := pullback.fst p q)
      (h₂₁ := ι) (h₂₂ := q) ?_ ?_ (IsPullback.of_hasPullback p q)
    · rw [pullback.lift_fst, spec_map_tower K L K']; exact H
    · rw [pullback.lift_snd]
  obtain ⟨hιflat, hιsurj⟩ := (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap L K'))).mpr
    (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)
  exact ⟨pullback.lift g (k ≫ ι) hw, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _,
    MorphismProperty.IsStableUnderBaseChange.of_isPullback hP.flip hιsurj, hP⟩

theorem nonvanishing_descends {X Y XL SK SL : Scheme.{u}} (g : Y ⟶ X) (k : Y ⟶ SK) (M : X.Modules)
    (gL : XL ⟶ X) (kL : XL ⟶ SL) (ι : SK ⟶ SL) (h : Y ⟶ XL)
    (hg : h ≫ gL = g) (hk : h ≫ kL = k ≫ ι) (hsurj : Surjective h)
    (l : List (Γ(SL, ⊤) × Γ(M, ⊤)))
    (t : Γ((Scheme.Modules.pullback g).obj M, ⊤))
    (ht : t = (l.map fun bm =>
      k.appTop (ι.appTop bm.1) • pullbackGlobalSections g M bm.2).sum)
    (hnv : Stacks.Ample.nonvanishingLocus ((Scheme.Modules.pullback g).obj M) t = Set.univ) :
    Stacks.Ample.nonvanishingLocus ((Scheme.Modules.pullback gL).obj M)
      (l.map fun bm => kL.appTop bm.1 • pullbackGlobalSections gL M bm.2).sum = Set.univ := by
  set N := (Scheme.Modules.pullback gL).obj M with hN
  let c := Stacks.AmpleFibreNeighbourhood.pullbackCompIsoOfEq h gL hg M
  have hterm : ∀ (b : Γ(SL, ⊤)) (m : Γ(M, ⊤)),
      c.hom.app ⊤ (pullbackGlobalSections h N (kL.appTop b • pullbackGlobalSections gL M m)) =
        k.appTop (ι.appTop b) • pullbackGlobalSections g M m := by
    intro b m
    rw [SectionsEqualizer.pullbackGlobalSections_smul]
    have hs : h.appTop (kL.appTop b) = k.appTop (ι.appTop b) := by
      have := congrArg (fun f : Y ⟶ SL => f.appTop) hk
      simp only [Scheme.Hom.comp_appTop] at this
      exact congrArg (fun f => f.hom b) this
    rw [Scheme.Modules.Hom.app_smul, hs]
    congr 1
    have h2 := Stacks.AmpleFibreNeighbourhood.app_pullbackCompIsoOfEq_pullbackSection h gL hg M ⊤
      (by simp) (by simp) m
    have e1 := Stacks.AmpleFibreNeighbourhood.pullbackSection_top_eq_pullbackGlobalSections gL M
      (by simp) m
    have e2 := Stacks.AmpleFibreNeighbourhood.pullbackSection_top_eq_pullbackGlobalSections g M
      (by simp) m
    rw [e1, e2] at h2
    exact h2
  have hsum : ∀ l' : List (Γ(SL, ⊤) × Γ(M, ⊤)),
      c.hom.app ⊤ (pullbackGlobalSections h N (l'.map fun bm =>
        kL.appTop bm.1 • pullbackGlobalSections gL M bm.2).sum) =
      (l'.map fun bm => k.appTop (ι.appTop bm.1) • pullbackGlobalSections g M bm.2).sum := by
    intro l'
    induction l' with
    | nil => simp
    | cons a l' ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [map_add, map_add, hterm, ih]
  set σ := (l.map fun bm => kL.appTop bm.1 • pullbackGlobalSections gL M bm.2).sum with hσ
  refine Set.eq_univ_of_forall fun x => ?_
  obtain ⟨y, rfl⟩ := hsurj.1 x
  refine (Stacks.NonvanishingPullback.mem_nonvanishingLocus_pullback_iff h N σ y).1 ?_
  have e1 := AlgebraicGeometry.Cube.nonvanishingLocus_hom_app_top_of_iso c
    (Stacks.NonvanishingPullback.pullbackGlobalSection h N σ)
  have e2 : c.hom.val.app (op ⊤) (Stacks.NonvanishingPullback.pullbackGlobalSection h N σ) = t := by
    have hb : Stacks.NonvanishingPullback.pullbackGlobalSection h N σ =
        pullbackGlobalSections h N σ := by
      rw [SectionsEqualizer.pullbackGlobalSections_unit]
      rfl
    rw [ht, hb]
    exact hsum l
  have hy : y ∈ Stacks.Ample.nonvanishingLocus ((Scheme.Modules.pullback g).obj M)
      (c.hom.val.app (op ⊤) (Stacks.NonvanishingPullback.pullbackGlobalSection h N σ)) := by
    rw [e2, hnv]; trivial
  exact (Set.ext_iff.1 e1 y).1 hy

theorem appTop_spec_map_inv {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) (a : A) :
    (Spec.map (CommRingCat.ofHom f)).appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a) =
      (Scheme.ΓSpecIso (CommRingCat.of B)).inv (f a) := by
  have := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom f)
  exact congrArg (fun m => m.hom a) this.symm

theorem exists_finite_subfield {K K' : Type u} [Field K] [Field K'] [Algebra K K']
    [Algebra.IsAlgebraic K K'] (bs : List Γ(Spec (CommRingCat.of K'), ⊤)) :
    ∃ (L : IntermediateField K K') (_ : FiniteDimensional K L)
      (r : Γ(Spec (CommRingCat.of K'), ⊤) → Γ(Spec (CommRingCat.of L), ⊤)),
      ∀ b ∈ bs, (Spec.map (CommRingCat.ofHom (algebraMap L K'))).appTop.hom (r b) = b := by
  classical
  let ψ := (Scheme.ΓSpecIso (CommRingCat.of K')).commRingCatIsoToRingEquiv
  let S : Set K' := {z | ∃ b ∈ bs, ψ b = z}
  have hS : S.Finite := (List.finite_toSet bs).image ψ |>.subset (by
    rintro z ⟨b, hb, rfl⟩; exact ⟨b, hb, rfl⟩)
  haveI : Finite S := hS.to_subtype
  let L : IntermediateField K K' := IntermediateField.adjoin K S
  have hfin : FiniteDimensional K L :=
    IntermediateField.finiteDimensional_adjoin fun z _ =>
      (Algebra.IsAlgebraic.isAlgebraic z).isIntegral
  refine ⟨L, hfin, fun b => if hb : ψ b ∈ L then
    (Scheme.ΓSpecIso (CommRingCat.of L)).inv ⟨ψ b, hb⟩ else 0, ?_⟩
  intro b hb
  have hmem : ψ b ∈ L := IntermediateField.subset_adjoin K S ⟨b, hb, rfl⟩
  show (Spec.map (CommRingCat.ofHom (algebraMap L K'))).appTop.hom
    (if hb : ψ b ∈ L then (Scheme.ΓSpecIso (CommRingCat.of L)).inv ⟨ψ b, hb⟩ else 0) = b
  rw [dif_pos hmem]
  rw [appTop_spec_map_inv (algebraMap L K') ⟨ψ b, hmem⟩]
  exact (Scheme.ΓSpecIso (CommRingCat.of K')).commRingCatIsoToRingEquiv.symm_apply_apply b

end KLOS.Descent

end
