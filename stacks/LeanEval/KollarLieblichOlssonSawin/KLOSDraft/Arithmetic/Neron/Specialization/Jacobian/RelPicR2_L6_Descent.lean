module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Points

set_option maxSynthPendingDepth 3

/-!
# Leaf L6, Galois descent of points of a scheme over `Spec A`

For a Galois extension of fields `L'/L` and a scheme `J` over `Spec A`, a point `b ∈ J(L')`
(over `A → L → L'`) fixed by `Gal(L'/L)` comes from a point of `J(L)`
(`exists_pts_of_galois_fixed`), and `J(L) → J(L')` is injective for any map of fields
(`ptsMap_injective`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.Neron.Spec.R2.L6

/-- Precomposing `Spec.map φ ≫ fromSpecResidueField x` with `Spec ι`. -/
theorem specMap_comp_symm {L L' : Type u} [Field L] [Field L'] (ι : L →+* L') {X : Scheme.{u}}
    (x : X) (φ : X.residueField x ⟶ CommRingCat.of L) :
    Spec.map (CommRingCat.ofHom ι) ≫ (Scheme.SpecToEquivOfField L X).symm ⟨x, φ⟩ =
      (Scheme.SpecToEquivOfField L' X).symm ⟨x, φ ≫ CommRingCat.ofHom ι⟩ := by
  simp only [Scheme.SpecToEquivOfField_symm_apply, ← Category.assoc, ← Spec.map_comp]

/-- `Spec` of a map of fields is an epimorphism of schemes. -/
theorem epi_specMap_of_field {L L' : Type u} [Field L] [Field L'] (ι : L →+* L') :
    Epi (Spec.map (CommRingCat.ofHom ι)) := by
  refine ⟨fun {Y} g1 g2 h => ?_⟩
  obtain ⟨⟨x1, φ1⟩, rfl⟩ := (Scheme.SpecToEquivOfField L Y).symm.surjective g1
  obtain ⟨⟨x2, φ2⟩, rfl⟩ := (Scheme.SpecToEquivOfField L Y).symm.surjective g2
  rw [specMap_comp_symm, specMap_comp_symm] at h
  have h' := (Scheme.SpecToEquivOfField L' Y).symm.injective h
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 h'
  have h3 := eq_of_heq h2
  have : Mono (CommRingCat.ofHom ι) := by
    exact ConcreteCategory.mono_of_injective _ ι.injective
  rw [cancel_mono] at h3
  rw [h3]

open KLOS.Neron.Spec in
/-- `J(L) → J(L')` is injective for a map of fields. -/
theorem ptsMap_injective {A : Type u} [CommRing A] (J : Over (Spec (CommRingCat.of A))) [GrpObj J]
    {L L' : Type u} [Field L] [Field L'] {ψ : A →+* L} {ψ' : A →+* L'} (ι : L →+* L')
    (h : ι.comp ψ = ψ') : Function.Injective (PtsAt.map J ι h) := by
  intro b1 b2 hb
  haveI := epi_specMap_of_field ι
  apply Over.OverMorphism.ext
  have h1 := congrArg (fun w => w.left) hb
  have h2 : (ptsHom ι h).left = Spec.map (CommRingCat.ofHom ι) := rfl
  simp only [PtsAt.map, MonoidHom.coe_mk, OneHom.coe_mk, Over.comp_left, h2] at h1
  exact (cancel_epi _).1 h1

theorem galois_comp_eq {A : Type u} [CommRing A] {L L' : Type u} [Field L] [Field L'] [Algebra L L']
    (ψ : A →+* L) (σ : L' ≃ₐ[L] L') :
    (σ : L' →+* L').comp ((algebraMap L L').comp ψ) = (algebraMap L L').comp ψ := by
  ext a
  simp

open KLOS.Neron.Spec in
/-- **Galois descent of points**: a point of `J(L')` fixed by `Gal(L'/L)` comes from `J(L)`. -/
theorem exists_pts_of_galois_fixed {A : Type u} [CommRing A]
    (J : Over (Spec (CommRingCat.of A))) [GrpObj J]
    {L L' : Type u} [Field L] [Field L'] [Algebra L L'] [FiniteDimensional L L'] [IsGalois L L'] (ψ : A →+* L)
    (b : PtsAt J ((algebraMap L L').comp ψ))
    (hb : ∀ σ : L' ≃ₐ[L] L',
      PtsAt.map J (σ : L' →+* L') (galois_comp_eq ψ σ) b = b) :
    ∃ b0 : PtsAt J ψ, PtsAt.map J (algebraMap L L') rfl b0 = b := by
  obtain ⟨⟨x, φ⟩, hxφ⟩ := (Scheme.SpecToEquivOfField L' J.left).symm.surjective b.left
  have hσ : ∀ σ : L' ≃ₐ[L] L', φ ≫ CommRingCat.ofHom (σ : L' →+* L') = φ := by
    intro σ
    have h1 := congrArg (fun w => w.left) (hb σ)
    have h2 : (ptsHom (σ : L' →+* L') (galois_comp_eq ψ σ)).left =
      Spec.map (CommRingCat.ofHom (σ : L' →+* L')) := rfl
    simp only [PtsAt.map, MonoidHom.coe_mk, OneHom.coe_mk, Over.comp_left, h2] at h1
    rw [← hxφ, specMap_comp_symm] at h1
    have h3 := (Scheme.SpecToEquivOfField L' J.left).symm.injective h1
    obtain ⟨-, h4⟩ := Sigma.mk.inj_iff.1 h3
    exact eq_of_heq h4
  have hmem : ∀ y, (φ.hom y : L') ∈ (algebraMap L L').range := by
    intro y
    obtain ⟨z0, hz0⟩ : ∃ z0 : L', z0 = φ.hom y := ⟨_, rfl⟩
    have : z0 ∈ (⊥ : IntermediateField L L') := by
      rw [IsGalois.mem_bot_iff_fixed]
      intro σ
      have := congrArg (fun w => w.hom y) (hσ σ)
      rw [hz0]
      simpa using this
    rw [IntermediateField.mem_bot] at this
    obtain ⟨z, hz⟩ := this
    exact ⟨z, hz.trans hz0⟩
  let e : L ≃+* (algebraMap L L').range := RingEquiv.ofBijective (algebraMap L L').rangeRestrict
    ⟨fun a b h => (algebraMap L L').injective (congrArg Subtype.val h),
      RingHom.rangeRestrict_surjective _⟩
  let φ1 : (J.left.residueField x) →+* (algebraMap L L').range :=
    φ.hom.codRestrict (algebraMap L L').range hmem
  let φ0 : (J.left.residueField x) →+* L := e.symm.toRingHom.comp φ1
  have hφ0 : (CommRingCat.ofHom φ0 ≫ CommRingCat.ofHom (algebraMap L L')) = φ := by
    ext y
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply]
    have h5 : (algebraMap L L') (φ0 y) = ((e (e.symm (φ1 y)) : (algebraMap L L').range) : L') := rfl
    rw [h5, RingEquiv.apply_symm_apply]
    rfl
  have hleft : Spec.map (CommRingCat.ofHom (algebraMap L L')) ≫
      (Spec.map (CommRingCat.ofHom φ0) ≫ J.left.fromSpecResidueField x) = b.left := by
    rw [← hxφ]
    simp only [Scheme.SpecToEquivOfField_symm_apply]
    rw [← Category.assoc, ← Spec.map_comp, hφ0]
  haveI := epi_specMap_of_field (algebraMap L L')
  have hw : (Spec.map (CommRingCat.ofHom φ0) ≫ J.left.fromSpecResidueField x) ≫ J.hom =
      (Over.mk (Spec.map (CommRingCat.ofHom ψ)) : Over (Spec (CommRingCat.of A))).hom := by
    rw [← cancel_epi (Spec.map (CommRingCat.ofHom (algebraMap L L')))]
    rw [← Category.assoc, hleft, Over.w b]
    show Spec.map (CommRingCat.ofHom ((algebraMap L L').comp ψ)) =
      Spec.map (CommRingCat.ofHom (algebraMap L L')) ≫ Spec.map (CommRingCat.ofHom ψ)
    rw [← Spec.map_comp]; rfl
  refine ⟨Over.homMk _ hw, ?_⟩
  apply Over.OverMorphism.ext
  exact hleft

end KLOS.Neron.Spec.R2.L6

end
