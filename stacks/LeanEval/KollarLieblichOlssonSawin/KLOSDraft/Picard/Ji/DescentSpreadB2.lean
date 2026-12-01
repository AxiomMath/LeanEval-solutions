module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.DescentSpreadB1
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GaloisInjective
public import StacksFrontier.AlgebraicGeometry.Chow.ZeroCyclesBertiniCutStep
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GaloisFiniteStage

set_option maxSynthPendingDepth 3

/-!
# Flat base change of global sections along a field extension, as a basis statement
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Stacks.AlgebraicGeometry.SectionsBaseChange

universe u

namespace KLOS.Ji

/-- A base-change comparison that is bijective carries a basis to a basis. -/
theorem exists_basis_of_bijective_liftBaseChange {R A M N ι : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module A N] [Module R N]
    [IsScalarTower R A N] (φ : M →ₗ[R] N) (hφ : Function.Bijective (φ.liftBaseChange A))
    (b : Module.Basis ι R M) : ∃ b' : Module.Basis ι A N, ∀ i, b' i = φ (b i) :=
  ⟨(b.baseChange A).map (LinearEquiv.ofBijective (φ.liftBaseChange A) hφ), fun i => by
    simp⟩

variable {k₀ k : Type u} [Field k₀] [Field k] [Algebra k₀ k] {X₀ : Scheme.{u}}
  (f₀ : X₀ ⟶ Spec (.of k₀)) (M₀ : X₀.Modules)

section General

variable {S T X Y : Scheme.{u}} {q : T ⟶ S} {iX : X ⟶ S} {p : Y ⟶ X} {k : Y ⟶ T}

theorem exists_basis_sectionsBaseChange (H : IsPullback p k iX q) [IsAffine S] [IsAffine T]
    [IsSeparated iX] [CompactSpace X] (F : X.Modules) [F.IsQuasicoherent]
    (hq : RingHom.Flat (q.appLE ⊤ ⊤ (le_preimage_top q ⊤)).hom) {ι : Type*} :
    letI := baseAlgebra q
    letI := baseModule iX F ⊤
    letI := baseModule (p ≫ iX) ((Scheme.Modules.pullback p).obj F) (p ⁻¹ᵁ ⊤)
    letI := baseModule k ((Scheme.Modules.pullback p).obj F) (p ⁻¹ᵁ ⊤)
    letI := baseTower H ((Scheme.Modules.pullback p).obj F) (p ⁻¹ᵁ ⊤)
    ∀ b : Module.Basis ι Γ(S, ⊤) Γ(F, ⊤),
      ∃ b' : Module.Basis ι Γ(T, ⊤) Γ((Scheme.Modules.pullback p).obj F, p ⁻¹ᵁ ⊤),
        ∀ i, b' i = pullbackUnitSections p F ⊤ (b i) := by
  letI := baseAlgebra q
  letI := baseModule iX F ⊤
  letI := baseModule (p ≫ iX) ((Scheme.Modules.pullback p).obj F) (p ⁻¹ᵁ ⊤)
  letI := baseModule k ((Scheme.Modules.pullback p).obj F) (p ⁻¹ᵁ ⊤)
  letI := baseTower H ((Scheme.Modules.pullback p).obj F) (p ⁻¹ᵁ ⊤)
  intro b
  have hbij := Stacks.FlatTrace.bijective_sectionsBaseChangeMap_of_isSeparated H F hq ⊤
    isCompact_univ
  obtain ⟨b', hb'⟩ := exists_basis_of_bijective_liftBaseChange
    (sectionsBaseChangeHom iX p F ⊤) hbij b
  exact ⟨b', hb'⟩

end General

variable {k₀ k : Type u} [Field k₀] [Field k] [Algebra k₀ k] {X₀ : Scheme.{u}}
  (f₀ : X₀ ⟶ Spec (.of k₀)) (M₀ : X₀.Modules)

theorem exists_bcBasis [IsSeparated f₀] [CompactSpace X₀] [M₀.IsQuasicoherent] {ι : Type*}
    (b₀ : Module.Basis ι k₀ (Stacks.Bertini.globalSections k₀ f₀ M₀)) :
    ∃ b : Module.Basis ι k (Stacks.Bertini.globalSections k (Lefschetz.bcStruct f₀ k)
      (Lefschetz.bcModule f₀ k M₀)), ∀ i, b i = Lefschetz.bcSec f₀ k M₀ (b₀ i) := by
  have H := IsPullback.of_hasPullback f₀ (Spec.map (CommRingCat.ofHom (algebraMap k₀ k)))
  have hflat : RingHom.Flat ((Spec.map (CommRingCat.ofHom (algebraMap k₀ k))).appLE ⊤ ⊤
      (le_preimage_top _ ⊤)).hom :=
    flat_appLE_Spec_map (CommRingCat.ofHom (algebraMap k₀ k))
      (RingHom.flat_algebraMap_iff.2 inferInstance)
  have key := exists_basis_sectionsBaseChange H M₀ hflat (ι := ι)
  letI := baseAlgebra (Spec.map (CommRingCat.ofHom (algebraMap k₀ k)))
  letI := baseModule f₀ M₀ ⊤
  letI := baseModule (pullback.fst f₀ (Spec.map (CommRingCat.ofHom (algebraMap k₀ k))) ≫ f₀)
    ((Scheme.Modules.pullback (pullback.fst f₀ (Spec.map (CommRingCat.ofHom (algebraMap k₀ k))))).obj M₀) (pullback.fst f₀ (Spec.map (CommRingCat.ofHom (algebraMap k₀ k))) ⁻¹ᵁ ⊤)
  letI := baseModule (pullback.snd f₀ (Spec.map (CommRingCat.ofHom (algebraMap k₀ k))))
    ((Scheme.Modules.pullback (pullback.fst f₀ (Spec.map (CommRingCat.ofHom (algebraMap k₀ k))))).obj M₀) (pullback.fst f₀ (Spec.map (CommRingCat.ofHom (algebraMap k₀ k))) ⁻¹ᵁ ⊤)
  letI := baseTower H ((Scheme.Modules.pullback (pullback.fst f₀ (Spec.map (CommRingCat.ofHom (algebraMap k₀ k))))).obj M₀) (pullback.fst f₀ (Spec.map (CommRingCat.ofHom (algebraMap k₀ k))) ⁻¹ᵁ ⊤)
  letI : Module k₀ Γ(M₀, ⊤) := inferInstanceAs (Module k₀ (Stacks.Bertini.globalSections k₀ f₀ M₀))
  let b₁ : Module.Basis ι k₀ Γ(M₀, ⊤) := b₀
  have hsm0 : ∀ (c : k₀) (x : Γ(M₀, ⊤)),
      (Scheme.ΓSpecIso (.of k₀)).symm.commRingCatIsoToRingEquiv c • x = c • x := by
    intro c x
    show ((f₀.appLE ⊤ ⊤ (le_preimage_top f₀ ⊤)).hom
      ((Scheme.ΓSpecIso (.of k₀)).inv.hom c)) • x =
      (show Γ(X₀, ⊤) from Stacks.Bertini.baseRingHom k₀ f₀ c) • x
    rw [Stacks.Chow.BertiniChain.baseRingHom_apply_eq]; rfl
  let hb0 : Module.Basis ι Γ(Spec (.of k₀), ⊤) Γ(M₀, ⊤) :=
    b₁.mapCoeffs (Scheme.ΓSpecIso (.of k₀)).symm.commRingCatIsoToRingEquiv hsm0
  obtain ⟨b', hb'⟩ := key hb0
  letI : Module k Γ((Scheme.Modules.pullback
      (pullback.fst f₀ (Spec.map (CommRingCat.ofHom (algebraMap k₀ k))))).obj M₀,
      pullback.fst f₀ (Spec.map (CommRingCat.ofHom (algebraMap k₀ k))) ⁻¹ᵁ ⊤) :=
    inferInstanceAs (Module k (Stacks.Bertini.globalSections k (Lefschetz.bcStruct f₀ k)
        (Lefschetz.bcModule f₀ k M₀)))
  have hsm : ∀ (c : Γ(Spec (.of k), ⊤)) (x : Γ((Scheme.Modules.pullback
      (pullback.fst f₀ (Spec.map (CommRingCat.ofHom (algebraMap k₀ k))))).obj M₀,
      pullback.fst f₀ (Spec.map (CommRingCat.ofHom (algebraMap k₀ k))) ⁻¹ᵁ ⊤)),
      (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv c • x = c • x := by
    intro c x
    have e1 := KLOS.Descent.appLE_preimage_top
      (pullback.fst f₀ (Spec.map (CommRingCat.ofHom (algebraMap k₀ k))))
      (pullback.snd f₀ (Spec.map (CommRingCat.ofHom (algebraMap k₀ k)))) (le_preimage_top _ _) c
    show (show Γ(pullback f₀ (Spec.map (CommRingCat.ofHom (algebraMap k₀ k))),
        pullback.fst f₀ (Spec.map (CommRingCat.ofHom (algebraMap k₀ k))) ⁻¹ᵁ ⊤) from
      Stacks.Bertini.baseRingHom k (pullback.snd f₀ (Spec.map (CommRingCat.ofHom (algebraMap k₀ k))))
        ((Scheme.ΓSpecIso (.of k)).hom.hom c)) • x =
      (show Γ(pullback f₀ (Spec.map (CommRingCat.ofHom (algebraMap k₀ k))),
        pullback.fst f₀ (Spec.map (CommRingCat.ofHom (algebraMap k₀ k))) ⁻¹ᵁ ⊤) from
        (pullback.snd f₀ (Spec.map (CommRingCat.ofHom (algebraMap k₀ k)))).appLE ⊤
          (pullback.fst f₀ (Spec.map (CommRingCat.ofHom (algebraMap k₀ k))) ⁻¹ᵁ ⊤)
          (le_preimage_top _ _) |>.hom c) • x
    rw [e1]
    simp only [Scheme.Hom.appTop]
    congr 1
    have h1 : (Scheme.ΓSpecIso (.of k)).inv.hom ((Scheme.ΓSpecIso (.of k)).hom.hom c) = c :=
      Iso.hom_inv_id_apply (Scheme.ΓSpecIso (.of k)) c
    show (pullback.snd f₀ (Spec.map (CommRingCat.ofHom (algebraMap k₀ k)))).appTop.hom
      ((Scheme.ΓSpecIso (.of k)).inv.hom ((Scheme.ΓSpecIso (.of k)).hom.hom c)) = _
    rw [h1]
  refine ⟨b'.mapCoeffs (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv hsm, fun i => ?_⟩
  have h1 : (b'.mapCoeffs (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv hsm) i = b' i :=
    Module.Basis.mapCoeffs_apply _ _ _ i
  have h2 : hb0 i = b₀ i := Module.Basis.mapCoeffs_apply _ _ _ i
  have h2 : hb0 i = b₀ i := Module.Basis.mapCoeffs_apply _ _ _ i
  have h3 : b' i = pullbackUnitSections (pullback.fst f₀ (Spec.map (CommRingCat.ofHom (algebraMap k₀ k)))) M₀ ⊤ (b₀ i) := by
    rw [hb' i, h2]
  have h4 := (AlgebraicGeometry.SectionsEqualizer.pullbackGlobalSections_unit
    (pullback.fst f₀ (Spec.map (CommRingCat.ofHom (algebraMap k₀ k)))) M₀ (b₀ i)).symm
  refine h1.trans ?_
  exact h3.trans h4

end KLOS.Ji

end
