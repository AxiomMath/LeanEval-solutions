module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.SectionRingProper

set_option maxSynthPendingDepth 3

/-!
# `X ≅ Proj R(D)` (KLOS EF-15)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order

universe u

namespace KLOS

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
variable {κ : Type u} [Field κ] [Algebra κ X.functionField] {D : Div X}

theorem range_comp_of_isIso {A B C : Scheme.{u}} (e : A ⟶ B) [IsIso e] (g : B ⟶ C) :
    Set.range (e ≫ g) = Set.range g := by
  have : Function.Surjective e := (Scheme.homeoOfIso (asIso e)).surjective
  ext z
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨e a, rfl⟩
  · rintro ⟨b, rfl⟩
    obtain ⟨a, rfl⟩ := this b
    exact ⟨a, rfl⟩

namespace Chart

variable [CompactSpace X] (c : Chart κ D) (hκ : IsConstantField X κ)

instance isIso_toSpecΓ : IsIso c.U.toSpecΓ := c.haff.isoSpec.isIso_hom

instance isIso_specMap_ringEquiv :
    IsIso (Spec.map (CommRingCat.ofHom (c.ringEquiv hκ).toRingHom)) :=
  (inferInstance : IsIso (Spec.map (c.ringEquiv hκ).toCommRingCatIso.hom))

theorem range_toProj :
    Set.range (c.toProj hκ) = (Proj.basicOpen (secGrade (secFamily κ D)) c.elt : Set _) := by
  unfold toProj
  rw [range_comp_of_isIso, range_comp_of_isIso]
  exact congrArg (fun U : (AlgebraicGeometry.Proj (secGrade (secFamily κ D))).Opens => ((U : Set ↑(AlgebraicGeometry.Proj (secGrade (secFamily κ D))))))
    (Proj.opensRange_awayι (secGrade (secFamily κ D)) c.elt c.elt_mem c.hn)

end Chart

variable [CompactSpace X]

theorem surjective_glueHom (hκ : IsConstantField X κ) (hD : IsBasisAmple X D) {K : Type u}
    [Field K] (f : X ⟶ Spec (.of K)) [IsProper f] :
    Function.Surjective (glueHom hκ hD) := by
  haveI := universallyClosed_glueHom hκ hD f
  obtain ⟨c, -⟩ := exists_chart hκ hD (genericPoint X)
  let 𝒜 := secGrade (secFamily κ D)
  have hc0 : c.elt ≠ 0 := by
    intro h
    apply c.hg0
    have := congrArg secEval h
    rwa [show secEval c.elt = c.g from secEval_secMonomial _ _ _, map_zero] at this
  let η : ProjectiveSpectrum 𝒜 :=
    { asHomogeneousIdeal := ⊥
      isPrime := by
        have : (⊥ : Ideal (SectionRing κ D)).IsPrime := inferInstance
        exact this
      not_irrelevant_le := fun h => hc0 (by
        have := h (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 c.hn c.elt_mem)
        exact Ideal.mem_bot.1 this) }
  have hη : (η : AlgebraicGeometry.Proj 𝒜) ∈ Set.range (glueHom hκ hD) := by
    have h1 : (η : AlgebraicGeometry.Proj 𝒜) ∈ Set.range (c.toProj hκ) := by
      rw [c.range_toProj hκ]
      show c.elt ∉ (⊥ : Ideal (SectionRing κ D))
      rw [Ideal.mem_bot]; exact hc0
    obtain ⟨y, hy⟩ := h1
    exact ⟨c.U.ι y, by rw [← hy, ← ι_glueHom hκ hD c]; rfl⟩
  have hclosed : IsClosed (Set.range (glueHom hκ hD)) :=
    (Scheme.Hom.isClosedMap (glueHom hκ hD)).isClosed_range
  obtain ⟨s, hs⟩ := (ProjectiveSpectrum.isClosed_iff_zeroLocus 𝒜 _).1 hclosed
  rw [hs] at hη
  intro z
  have : z ∈ Set.range (glueHom hκ hD) := by
    rw [hs]
    show z ∈ ProjectiveSpectrum.zeroLocus 𝒜 s
    intro a ha
    have h0 : a ∈ (⊥ : Ideal (SectionRing κ D)) := hη ha
    rw [Ideal.mem_bot.1 h0]
    exact zero_mem _
  exact this

theorem glueHom_preimage_basicOpen_chart (hκ : IsConstantField X κ) (hD : IsBasisAmple X D)
    (c : Chart κ D) :
    glueHom hκ hD ⁻¹ᵁ Proj.basicOpen (secGrade (secFamily κ D)) c.elt = c.U := by
  apply TopologicalSpace.Opens.ext
  ext x
  exact mem_basicOpen_glueHom hκ hD c.hn c.hg0 c.hg x

theorem isOpenImmersion_glueHom (hκ : IsConstantField X κ) (hD : IsBasisAmple X D) {K : Type u}
    [Field K] (f : X ⟶ Spec (.of K)) [IsProper f] : IsOpenImmersion (glueHom hκ hD) := by
  have hsurj := surjective_glueHom hκ hD f
  have hcov : ⨆ c : Chart κ D, Proj.basicOpen (secGrade (secFamily κ D)) c.elt = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨x, rfl⟩ := hsurj z
    obtain ⟨c, hc⟩ := exists_chart hκ hD x
    refine TopologicalSpace.Opens.mem_iSup.2 ⟨c, ?_⟩
    have : x ∈ glueHom hκ hD ⁻¹ᵁ Proj.basicOpen (secGrade (secFamily κ D)) c.elt := by
      rw [glueHom_preimage_basicOpen_chart]; exact hc
    exact this
  rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @IsOpenImmersion) _ hcov]
  intro c
  haveI : IsOpenImmersion (c.toProj hκ) := by
    unfold Chart.toProj
    haveI : IsIso (Spec.map (CommRingCat.ofHom (c.ringEquiv hκ).toRingHom)) :=
      (inferInstance : IsIso (Spec.map (c.ringEquiv hκ).toCommRingCatIso.hom))
    infer_instance
  have e := glueHom_preimage_basicOpen_chart hκ hD c
  have h1 : (glueHom hκ hD ∣_ Proj.basicOpen (secGrade (secFamily κ D)) c.elt) ≫
      (Proj.basicOpen (secGrade (secFamily κ D)) c.elt).ι =
      (X.isoOfEq e).hom ≫ c.toProj hκ := by
    rw [morphismRestrict_ι, ← ι_glueHom hκ hD c, ← Category.assoc, Scheme.isoOfEq_hom_ι]
  haveI : IsOpenImmersion ((glueHom hκ hD ∣_ Proj.basicOpen (secGrade (secFamily κ D)) c.elt) ≫
      (Proj.basicOpen (secGrade (secFamily κ D)) c.elt).ι) := by
    rw [h1]; infer_instance
  exact IsOpenImmersion.of_comp _ (Proj.basicOpen (secGrade (secFamily κ D)) c.elt).ι

/-- `X ≅ Proj R(D)`. -/
def isoProj (hκ : IsConstantField X κ) (hD : IsBasisAmple X D) {K : Type u}
    [Field K] (f : X ⟶ Spec (.of K)) [IsProper f] : X ≅ Proj (secGrade (secFamily κ D)) :=
  haveI := isOpenImmersion_glueHom hκ hD f
  haveI : Surjective (glueHom hκ hD) := ⟨surjective_glueHom hκ hD f⟩
  haveI : IsIso (glueHom hκ hD) := (isIso_iff_isOpenImmersion_and_surjective _).2 ⟨inferInstance, inferInstance⟩
  asIso (glueHom hκ hD)

end KLOS

end
