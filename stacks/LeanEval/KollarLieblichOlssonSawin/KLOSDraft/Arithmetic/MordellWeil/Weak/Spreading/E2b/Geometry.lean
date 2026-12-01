module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Spreading.E2b.Algebra
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Spreading.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties

set_option maxSynthPendingDepth 3

/-!
# E2b, geometric part: generic flatness for a morphism of finite type to `Spec R₁`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

universe u

namespace KLOS.MordellWeil.Weak.Spreading.E2b

/-- Affine case: `Spec B ⟶ Spec R₁` of finite type. -/
theorem exists_flat_pullback_spec {R R₁ B : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [CommRing R₁] [Algebra R R₁] (s : R) [IsLocalization.Away s R₁]
    [CommRing B] (φ : R₁ →+* B) (hφ : φ.FiniteType) :
    ∃ f : R, f ≠ 0 ∧ ∀ t : R, f ∣ t → ∀ (R₃ : Type u) [CommRing R₃] [Algebra R R₃]
      [IsLocalization.Away t R₃] [Algebra R₁ R₃] [IsScalarTower R R₁ R₃],
      Flat (pullback.snd (Spec.map (CommRingCat.ofHom φ)) (Spec.map (CommRingCat.ofHom (algebraMap R₁ R₃)))) := by
  algebraize [φ]
  letI : Algebra R B := ((algebraMap R₁ B).comp (algebraMap R R₁)).toAlgebra
  haveI : IsScalarTower R R₁ B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.FiniteType R₁ B := hφ
  haveI : Algebra.FiniteType R R₁ := by
    haveI : Algebra.FinitePresentation R R₁ := IsLocalization.Away.finitePresentation s
    infer_instance
  haveI : Algebra.FiniteType R B := Algebra.FiniteType.trans (S := R₁) inferInstance inferInstance
  obtain ⟨f, hf, h⟩ := exists_flat_tensor (R := R) (R₁ := R₁) (B := B) s
  refine ⟨f, hf, fun t hft R₃ _ _ _ _ _ => ?_⟩
  have h1 : Flat (Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight.toRingHom : R₃ →+* B ⊗[R₁] R₃))) :=
    (Flat.SpecMap_iff).mpr (h t hft R₃)
  have h2 := pullbackSpecIso_hom_snd R₁ B R₃
  rw [← h2]
  haveI : Flat (pullbackSpecIso R₁ B R₃).hom := inferInstance
  exact Flat.comp _ _ (hg := h1)

/-- Affine source: `Y ⟶ Spec R₁` of locally finite type with `Y` affine. -/
theorem exists_flat_pullback_affine {R R₁ : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [CommRing R₁] [Algebra R R₁] (s : R) [IsLocalization.Away s R₁]
    (Y : Scheme.{u}) [IsAffine Y] (g : Y ⟶ Spec (.of R₁)) [LocallyOfFiniteType g] :
    ∃ f : R, f ≠ 0 ∧ ∀ t : R, f ∣ t → ∀ (R₃ : Type u) [CommRing R₃] [Algebra R R₃]
      [IsLocalization.Away t R₃] [Algebra R₁ R₃] [IsScalarTower R R₁ R₃],
      Flat (pullback.snd g (Spec.map (CommRingCat.ofHom (algebraMap R₁ R₃)))) := by
  let e : Y ≅ Spec Γ(Y, ⊤) := Y.isoSpec
  let g' : Spec Γ(Y, ⊤) ⟶ Spec (.of R₁) := e.inv ≫ g
  haveI : LocallyOfFiniteType g' := inferInstance
  let φ : CommRingCat.of R₁ ⟶ Γ(Y, ⊤) := Spec.preimage g'
  have hφ : Spec.map φ = g' := Spec.map_preimage g'
  have hfin : φ.hom.FiniteType := by
    rw [← HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), hφ]; infer_instance
  obtain ⟨f, hf, h⟩ := exists_flat_pullback_spec (R := R) s φ.hom hfin
  refine ⟨f, hf, fun t hft R₃ _ _ _ _ _ => ?_⟩
  have h1 := h t hft R₃
  rw [show CommRingCat.ofHom φ.hom = φ from rfl, hφ] at h1
  let M := pullback.map g' (Spec.map (CommRingCat.ofHom (algebraMap R₁ R₃))) g
    (Spec.map (CommRingCat.ofHom (algebraMap R₁ R₃))) e.inv (𝟙 _) (𝟙 _) (by simp [g']) (by simp)
  have hM : pullback.snd g' (Spec.map (CommRingCat.ofHom (algebraMap R₁ R₃))) =
      M ≫ pullback.snd g (Spec.map (CommRingCat.ofHom (algebraMap R₁ R₃))) := by
    simp only [M, pullback.map, Category.comp_id, pullback.lift_snd]
  have hM' : pullback.snd g (Spec.map (CommRingCat.ofHom (algebraMap R₁ R₃))) =
      inv M ≫ pullback.snd g' (Spec.map (CommRingCat.ofHom (algebraMap R₁ R₃))) := by
    rw [hM]; simp
  rw [hM']
  haveI : Flat (inv M) := inferInstance
  haveI := h1
  exact Flat.comp _ _

/-- **Generic flatness for a morphism `X ⟶ Spec R₁` of finite type** (qc + locally of finite type):
there is `t₀ ≠ 0` such that every base change to `R[1/t]`, `t₀ ∣ t`, is flat. -/
theorem exists_flat_pullback {R R₁ : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [CommRing R₁] [Algebra R R₁] (s : R) [IsLocalization.Away s R₁]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of R₁)) [LocallyOfFiniteType f] [QuasiCompact f] :
    ∃ f₀ : R, f₀ ≠ 0 ∧ ∀ t : R, f₀ ∣ t → ∀ (R₃ : Type u) [CommRing R₃] [Algebra R R₃]
      [IsLocalization.Away t R₃] [Algebra R₁ R₃] [IsScalarTower R R₁ R₃],
      Flat (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R₁ R₃)))) := by
  classical
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  let 𝒰 := X.affineCover.finiteSubcover
  have key : ∀ i : 𝒰.I₀, ∃ f₀ : R, f₀ ≠ 0 ∧ ∀ t : R, f₀ ∣ t → ∀ (R₃ : Type u) [CommRing R₃]
      [Algebra R R₃] [IsLocalization.Away t R₃] [Algebra R₁ R₃] [IsScalarTower R R₁ R₃],
      Flat (pullback.snd (𝒰.f i ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap R₁ R₃)))) :=
    fun i => exists_flat_pullback_affine (R := R) s (𝒰.X i) (𝒰.f i ≫ f)
  choose f₀ hf₀ h using key
  refine ⟨∏ i, f₀ i, Finset.prod_ne_zero_iff.mpr fun i _ => hf₀ i, fun t ht R₃ _ _ _ _ _ => ?_⟩
  haveI : IsZariskiLocalAtSource @Flat :=
    @HasRingHomProperty.instIsZariskiLocalAtSource @Flat RingHom.Flat _
  rw [IsZariskiLocalAtSource.iff_of_openCover (P := @Flat)
    (Scheme.Pullback.openCoverOfLeft 𝒰 f (Spec.map (CommRingCat.ofHom (algebraMap R₁ R₃))))]
  intro (i : 𝒰.I₀)
  have := h i t ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).trans ht) R₃
  have e : (Scheme.Pullback.openCoverOfLeft 𝒰 f
      (Spec.map (CommRingCat.ofHom (algebraMap R₁ R₃)))).f i ≫
      pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R₁ R₃))) =
      pullback.snd (𝒰.f i ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap R₁ R₃))) := by
    simp only [Scheme.Pullback.openCoverOfLeft, pullback.map]
    exact pullback.lift_snd _ _ _
  rw [e]
  exact this

end KLOS.MordellWeil.Weak.Spreading.E2b

end
