module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilDefs
public import StacksFrontier.AlgebraicGeometry.Properties.RegularCharacterization
public import StacksFrontier.AlgebraicGeometry.Properties.Regular
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.CoheightClosed
public import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportSpecialization
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilCurve
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilFormZero

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Helpers for `PencilData.V_instances` and `PencilData.exists_labelling`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace KLOS.Lsim.Dense

theorem regularLocus_instances {S : Scheme.{u}} [IsIntegral S] [IsLocallyNoetherian S]
    (V : S.Opens) (hV : (V : Set S) = {x | IsRegularLocalRing (S.presheaf.stalk x)}) :
    IsIntegral V.toScheme ∧ IsLocallyNoetherian V.toScheme ∧ IsNormal V.toScheme := by
  have hne : Nonempty V := by
    refine ⟨⟨genericPoint S, ?_⟩⟩
    rw [← SetLike.mem_coe, hV]
    show IsRegularLocalRing (S.presheaf.stalk (genericPoint S))
    infer_instance
  haveI : IsIntegral V.toScheme := inferInstance
  have hreg : IsRegular V.toScheme := by
    have h := (isRegular_tfae V.toScheme).out 1 2
    refine h.2 ⟨inferInstance, fun x => ?_⟩
    have hx : V.ι x ∈ (V : Set S) := x.2
    rw [hV] at hx
    haveI h2 : IsRegularLocalRing (S.presheaf.stalk x.1) := hx
    exact .of_ringEquiv (V.stalkIso x).commRingCatIsoToRingEquiv.symm
  exact ⟨inferInstance, inferInstance, isNormal_of_isRegular _ hreg⟩

open scoped Stacks.ModuleStalk in
theorem mem_zeroSetOf_pencilSec {S : Scheme.{u}} {K : Type u} [Field K] (gS : S ⟶ Spec (.of K))
    {L : S.Modules} [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L]
    (s₀ s₁ : Γ(L, ⊤)) (u : K) {x : S} (h0 : x ∈ zeroSetOf L s₀) (h1 : x ∈ zeroSetOf L s₁) :
    x ∈ zeroSetOf L (KLOS.pencilSec L s₀ s₁ u gS) := by
  have key : ∀ s : Γ(L, ⊤), x ∈ zeroSetOf L s ↔
      (L.presheaf.Γgerm x).hom s ∈ Stacks.ModuleStalk.maximalSmul L x := by
    intro s
    unfold zeroSetOf
    rw [Set.mem_compl_iff, Stacks.Ample.mem_nonvanishingLocus_iff, not_not]
  rw [key] at h0 h1 ⊢
  unfold KLOS.pencilSec
  rw [map_add, Stacks.ModuleStalk.Γgerm_smul]
  exact Submodule.add_mem _ h0 (Submodule.smul_mem _ _ h1)

theorem PencilData.exists_labelling_aux {S : Scheme.{u}} [IsIntegral S] [IsLocallyNoetherian S]
    {K : Type u} [Field K] {gS : S ⟶ Spec (.of K)} {W : Type u}
    {L : S.Modules} [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L]
    {s₀ s₁ : Γ(L, ⊤)} {c : Option W → CodimOne S} (P : PencilData gS L s₀ s₁ c) (u : K)
    (hu : u ∈ P.G) :
    haveI := (P.hG u hu).1
    haveI := (P.hG u hu).2.1
    ∃ pu : Fin P.r → CodimOne (KLOS.pencilMember L s₀ s₁ u gS),
      ∀ i, (Stacks.Chow.zeroSchemeOfSection S L (KLOS.pencilSec L s₀ s₁ u gS)).subschemeι
        (pu i).1 = P.p i := by
  haveI := (P.hG u hu).1
  haveI := (P.hG u hu).2.1
  have hsm := (P.hG u hu).2.2.1
  have hmem : ∀ i, P.p i ∈ Set.range
      (Stacks.Chow.zeroSchemeOfSection S L (KLOS.pencilSec L s₀ s₁ u gS)).subschemeι := by
    intro i
    rw [range_zeroScheme_subschemeι]
    have : P.p i ∈ zeroSetOf L s₀ ∩ zeroSetOf L s₁ := by
      rw [P.base_eq]; exact ⟨i, rfl⟩
    exact mem_zeroSetOf_pencilSec gS s₀ s₁ u this.1 this.2
  choose y hy using hmem
  refine ⟨fun i => ⟨y i, ?_⟩, hy⟩
  haveI : Nonempty (KLOS.pencilMember L s₀ s₁ u gS) := ⟨y i⟩
  have hdim := topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field
    (Y := KLOS.pencilMember L s₀ s₁ u gS) 1
    ((Stacks.Chow.zeroSchemeOfSection S L (KLOS.pencilSec L s₀ s₁ u gS)).subschemeι ≫ gS)
  refine coheight_eq_one_of_isClosed (by simpa using hdim) ?_
  have hemb := (Stacks.Chow.zeroSchemeOfSection S L
    (KLOS.pencilSec L s₀ s₁ u gS)).subschemeι.isClosedEmbedding
  rw [hemb.isClosed_iff_image_isClosed, Set.image_singleton, hy i]
  exact P.p_closed i

end KLOS.Lsim.Dense

end
