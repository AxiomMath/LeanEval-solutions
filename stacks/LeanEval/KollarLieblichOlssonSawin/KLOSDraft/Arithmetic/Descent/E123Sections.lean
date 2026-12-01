module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.E123NodesBase
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.E123Ring
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.E123Extend
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Points
public import StacksFrontier.AlgebraicGeometry.Morphisms.Valuative.Extension

set_option maxSynthPendingDepth 3

/-!
# Sections of an abelian scheme over a Dedekind domain are the rational points
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  CartesianMonoidalCategory KLOS.Neron.Spec

universe u

namespace KLOS.Descent.E123

variable (Abar K' : Type u) [CommRing Abar] [IsDomain Abar] [Field K'] [Algebra Abar K']
  [IsFractionRing Abar K']
  (J : Over (Spec (CommRingCat.of Abar))) [GrpObj J]

/-- the morphism `Spec K' ⟶ Spec Abar` is dominant. -/
instance isDominant_specK : IsDominant (Spec.map (CommRingCat.ofHom (algebraMap Abar K'))) := by
  refine ⟨?_⟩
  have h := (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical (algebraMap Abar K')).2
    (by
      rw [(RingHom.injective_iff_ker_eq_bot _).1 (IsFractionRing.injective Abar K')]
      exact bot_le)
  exact h

theorem ofSection_left (s : Sections J) :
    (PtsAt.ofSection J (algebraMap Abar K') s).left =
      Spec.map (CommRingCat.ofHom (algebraMap Abar K')) ≫ s.left := by
  rfl

theorem ofSection_injective [IsAbelianScheme J] :
    Function.Injective (PtsAt.ofSection J (algebraMap Abar K')) := by
  intro s t hst
  have h1 : Spec.map (CommRingCat.ofHom (algebraMap Abar K')) ≫ s.left =
      Spec.map (CommRingCat.ofHom (algebraMap Abar K')) ≫ t.left := by
    have := congrArg (fun m => m.left) hst
    simpa [ofSection_left] using this
  haveI : IsSeparated J.hom := inferInstance
  haveI : IsReduced (Spec (CommRingCat.of Abar)) := inferInstance
  have h2 : (s.left : Spec (CommRingCat.of Abar) ⟶ J.left) = t.left :=
    ext_of_isDominant_of_isSeparated (X := Spec (CommRingCat.of Abar)) J.hom
      (by rw [Over.w s, Over.w t]) _ h1
  exact Over.OverMorphism.ext h2


/-- A point of a finite-type `Spec Abar`-scheme over the generic point extends over a principal open. -/
theorem exists_open_extension (Y : Scheme.{u}) (pY : Y ⟶ Spec (CommRingCat.of Abar))
    [LocallyOfFiniteType pY] (y : Spec (CommRingCat.of K') ⟶ Y)
    (hy : y ≫ pY = Spec.map (CommRingCat.ofHom (algebraMap Abar K'))) :
    ∃ (a : Abar) (_ : a ≠ 0) (f : Spec (CommRingCat.of (Localization.Away a)) ⟶ Y),
      f ≫ pY = Spec.map (CommRingCat.ofHom (algebraMap Abar (Localization.Away a))) ∧
      Spec.map (CommRingCat.ofHom (Localization.mapToFractionRing K' (Submonoid.powers a)
        (Localization.Away a) (powers_le_nonZeroDivisors_of_noZeroDivisors ‹a ≠ 0›)).toRingHom) ≫ f = y := by
  classical
  obtain ⟨x0⟩ : Nonempty (Spec (CommRingCat.of K')) := inferInstance
  let p : Y := y x0
  let 𝒰 := Y.affineCover
  let i := 𝒰.idx p
  have hrange : Set.range y ⊆ Set.range (𝒰.f i) := by
    rintro _ ⟨x, rfl⟩
    have : x = x0 := Subsingleton.elim _ _
    subst this
    exact 𝒰.covers p
  let y' : Spec (CommRingCat.of K') ⟶ 𝒰.X i := IsOpenImmersion.lift (𝒰.f i) y hrange
  have hy' : y' ≫ 𝒰.f i = y := IsOpenImmersion.lift_fac _ _ _
  let R := Γ(𝒰.X i, ⊤)
  let e : 𝒰.X i ≅ Spec R := (𝒰.X i).isoSpec
  let ι' : Spec R ⟶ Y := e.inv ≫ 𝒰.f i
  let φ0 : R ⟶ CommRingCat.of K' := Spec.preimage (y' ≫ e.hom)
  have hφ0 : Spec.map φ0 = y' ≫ e.hom := Spec.map_preimage _
  let θ : CommRingCat.of Abar ⟶ R := Spec.preimage (ι' ≫ pY)
  have hθ : Spec.map θ = ι' ≫ pY := Spec.map_preimage _
  haveI : LocallyOfFiniteType (Spec.map θ) := by rw [hθ]; infer_instance
  have hθft : θ.hom.FiniteType := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 inferInstance
  letI : Algebra Abar R := θ.hom.toAlgebra
  haveI : Algebra.FiniteType Abar R := hθft
  have hcomm : φ0.hom.comp (algebraMap Abar R) = algebraMap Abar K' := by
    have h1 : Spec.map (θ ≫ φ0) = Spec.map (CommRingCat.ofHom (algebraMap Abar K')) := by
      rw [Spec.map_comp, hφ0, hθ]
      simp only [ι', Category.assoc, Iso.hom_inv_id_assoc]
      rw [← Category.assoc y' (𝒰.f i), hy', hy]
    have h2 := Spec.map_injective h1
    exact congrArg (fun g => g.hom) h2
  letI : Algebra R K' := φ0.hom.toAlgebra
  haveI : IsScalarTower Abar R K' := IsScalarTower.of_algebraMap_eq fun x => (RingHom.congr_fun hcomm x).symm
  obtain ⟨a, ha, ψ, hψ⟩ := exists_away_lift Abar K' R (IsScalarTower.toAlgHom Abar R K')
  refine ⟨a, ha, Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ ι', ?_, ?_⟩
  · rw [Category.assoc, ← hθ, ← Spec.map_comp]
    congr 1
    ext x
    exact ψ.commutes x
  · have h3 : CommRingCat.ofHom ψ.toRingHom ≫ CommRingCat.ofHom
        (Localization.mapToFractionRing K' (Submonoid.powers a) (Localization.Away a)
          (powers_le_nonZeroDivisors_of_noZeroDivisors ha)).toRingHom = φ0 := by
      ext x
      have := congrArg (fun F => F x) hψ
      exact this
    rw [← Category.assoc, ← Spec.map_comp, h3, hφ0]
    simp only [ι', Category.assoc, Iso.hom_inv_id_assoc]
    exact hy'


theorem ofSection_surjective [IsNoetherianRing Abar] [IsIntegrallyClosed Abar] [Ring.KrullDimLE 1 Abar]
    [IsAbelianScheme J] :
    Function.Surjective (PtsAt.ofSection J (algebraMap Abar K')) := by
  intro y
  have hy : y.left ≫ J.hom = Spec.map (CommRingCat.ofHom (algebraMap Abar K')) := Over.w y
  obtain ⟨a, ha, f, hf, hfy⟩ := exists_open_extension Abar K' J.left J.hom y.left hy
  obtain ⟨g, hg1, hg2⟩ := section_extension J.left J.hom a ha f hf
  let s : Sections J := Over.homMk (U := 𝟙_ (Over (Spec (CommRingCat.of Abar)))) g (by
    simpa using hg1)
  refine ⟨s, ?_⟩
  refine Over.OverMorphism.ext ?_
  show Spec.map (CommRingCat.ofHom (algebraMap Abar K')) ≫ g = y.left
  rw [← hfy, ← hg2, ← Category.assoc, ← Spec.map_comp]
  congr 2
  ext x
  exact ((Localization.mapToFractionRing K' (Submonoid.powers a) (Localization.Away a)
    (powers_le_nonZeroDivisors_of_noZeroDivisors ha)).commutes x).symm

end KLOS.Descent.E123

end
