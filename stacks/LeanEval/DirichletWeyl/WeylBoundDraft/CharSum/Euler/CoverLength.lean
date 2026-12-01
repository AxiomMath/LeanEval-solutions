module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CoverDeckRegularDescent
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CompactSupportIntegralCover
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CompactSupportCompactificationIndependence
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.PointClassNonzeroTransport
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.EtaleModuleTorsionReduction
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TorsionModulesCurves.FiniteCohomology
public import StacksFrontier.AlgebraicGeometry.NagataNormalization.Basic
public import StacksFrontier.AlgebraicGeometry.NagataNormalization.FiniteType
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Euler.CoverLengthAux
import Mathlib

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# `RΓ_c(Z, K) ≅ RΓ_c(W, φ_* K)` for a finite morphism `φ : Z ⟶ W` (any compactifications)

Auxiliary results for `lengthEuler_cover` (`CoverMultiplicativity.lean`).

* `exists_integralCompactification`: a finite morphism `φ : Z ⟶ W` of reduced-source schemes over
  `k` extends to an integral morphism of compactifications `Z̄ ⟶ W̄` with `Z = Z̄ ×_{W̄} W`
  (`Z̄` = normalisation of `W̄` in `Z`, Zariski's Main Theorem + Tag 03GR).
* `exists_compactSupportCohomologyGroupIso_directImage`: `Hⁱ_c(Z, K) ≅ Hⁱ_c(W, φ_* K)` for
  every compactification `jZ`, `jW` and torsion `K`.
* `directImage_constantSheaf_iso_regularDescent`: `(e ≫ π)_* Λ ≅ D(Λ[H])|_Λ`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.SmallEtale
open Stacks.Frobenius CategoryTheory.FilteredDerived

universe u

namespace DirichletWeylBound.CharSum

open Stacks.EtaleCohomology

attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize

/-- **Integral compactification of a finite morphism.** If `φ : Z ⟶ W` is finite with `Z` reduced
and `jW` compactifies `W` over `k`, then there is a compactification `jZ` of `Z` over `k`
(`fZ = φ ≫ fW`) with an integral morphism `φ̄ : Z̄ ⟶ W̄` over `k`, such that `Z = Z̄ ×_{W̄} W`.
(`Z̄` is the normalisation of `W̄` in `Z`: Mathlib's `Scheme.Hom.normalization`; `Z ⟶ Z̄` is an open
immersion by Zariski's Main Theorem; `Z̄ ⟶ W̄` is finite by Stacks 03GR since `W̄` is Nagata;
`Z̄ ×_{W̄} W` is the normalisation of `W` in `Z`, which is `Z` as `φ` is integral.) -/
theorem exists_integralCompactification {k : Type u} [Field k] {Z W : Scheme.{u}}
    (fW : W ⟶ Spec (.of k)) [LocallyOfFiniteType fW] [QuasiCompact fW] [IsSeparated fW]
    (jW : CompactificationOf (Over.mk fW)) (φ : Z ⟶ W) [IsFinite φ] [IsReduced Z]
    (fZ : Z ⟶ Spec (.of k)) (hf : fZ = φ ≫ fW) :
    ∃ (jZ : CompactificationOf (Over.mk fZ)) (φb : jZ.space ⟶ jW.space),
      IsIntegralHom φb ∧ φb ≫ jW.toBase = jZ.toBase ∧
        Nonempty (IsPullback φ jZ.immersion jW.immersion φb) := by
  subst hf
  have : LocallyOfFiniteType φ :=
    ((IsFinite.iff_isIntegralHom_and_locallyOfFiniteType φ).mp ‹_›).2
  set g : W ⟶ jW.space := jW.immersion with hg
  let f₀ : Z ⟶ jW.space := φ ≫ g
  have : IsNagataScheme jW.space := isNagataScheme_of_locallyOfFiniteType_over_field k jW.toBase
  have h1 : LocallyOfFiniteType f₀ := inferInstanceAs (LocallyOfFiniteType (φ ≫ g))
  have h2 : QuasiCompact f₀ := inferInstanceAs (QuasiCompact (φ ≫ g))
  have h3 : IsSeparated f₀ := inferInstanceAs (IsSeparated (φ ≫ g))
  have p1 : IsProper φ := inferInstance
  have t1 : IsSeparated φ := inferInstance
  have t2 : IsSeparated g := inferInstance
  have s1 : QuasiSeparated φ := quasiSeparated_of_isSeparated' φ
  have s2 : QuasiSeparated g := quasiSeparated_of_isSeparated' g
  have h4 : QuasiSeparated f₀ := inferInstanceAs (QuasiSeparated (φ ≫ g))
  have q1 : LocallyQuasiFinite φ := inferInstance
  have q2 : LocallyQuasiFinite g := inferInstance
  have h5 : LocallyQuasiFinite f₀ := inferInstanceAs (LocallyQuasiFinite (φ ≫ g))
  have : IsFinite f₀.fromNormalization :=
    isFinite_fromNormalization_of_locallyOfFiniteType f₀ ‹_›
  have : IsOpenImmersion f₀.toNormalization := inferInstance
  have : IsOpenImmersion g := inferInstance
  have hcomm : f₀.toNormalization ≫ f₀.fromNormalization = f₀ :=
    f₀.toNormalization_fromNormalization
  have hw : f₀.toNormalization ≫ (f₀.fromNormalization ≫ jW.toBase) = φ ≫ fW := by
    rw [← Category.assoc, hcomm, Category.assoc, CompactificationOf.immersion_toBase jW]
  have : IsProper (f₀.fromNormalization ≫ jW.toBase) := inferInstance
  let jZ : CompactificationOf (Over.mk (φ ≫ fW)) :=
    ⟨StructuredArrow.mk (Y := Over.mk (f₀.fromNormalization ≫ jW.toBase))
      (Over.homMk (U := Over.mk (φ ≫ fW)) (V := Over.mk (f₀.fromNormalization ≫ jW.toBase))
        f₀.toNormalization hw),
      ⟨inferInstanceAs (IsOpenImmersion f₀.toNormalization),
        inferInstanceAs (IsProper (f₀.fromNormalization ≫ jW.toBase))⟩⟩
  refine ⟨jZ, f₀.fromNormalization, inferInstance, rfl, ⟨?_⟩⟩
  change IsPullback φ f₀.toNormalization g f₀.fromNormalization
  refine IsPullback.flip ?_
  have hsnd : pullback.snd f₀ g = pullback.fst f₀ g ≫ φ := by
    rw [← cancel_mono g, Category.assoc]; exact (pullback.condition (f := f₀) (g := g)).symm
  have hs0 : 𝟙 Z ≫ f₀ = φ ≫ g := Category.id_comp _
  let s : Z ⟶ pullback f₀ g := pullback.lift (𝟙 Z) φ hs0
  have hs1 : s ≫ pullback.fst f₀ g = 𝟙 Z := pullback.lift_fst _ _ _
  have hs2 : s ≫ pullback.snd f₀ g = φ := pullback.lift_snd _ _ _
  have : IsIso s := ⟨pullback.fst f₀ g, hs1, by
    apply pullback.hom_ext
    · rw [Category.assoc, hs1, Category.comp_id, Category.id_comp]
    · rw [Category.assoc, hs2, ← hsnd, Category.id_comp]⟩
  have : IsIntegralHom (pullback.snd f₀ g) := by
    have : pullback.snd f₀ g = inv s ≫ φ := by rw [IsIso.eq_inv_comp]; exact hs2
    rw [this]; infer_instance
  have : IsIso (pullback.snd f₀ g).toNormalization := inferInstance
  have : IsIso (f₀.normalizationPullback g) := inferInstance
  let L : Z ⟶ pullback f₀.fromNormalization g :=
    pullback.lift f₀.toNormalization φ hcomm
  have hL1 : L ≫ pullback.fst _ _ = f₀.toNormalization := pullback.lift_fst _ _ _
  have hL2 : L ≫ pullback.snd _ _ = φ := pullback.lift_snd _ _ _
  have hL : L = s ≫ (pullback.snd f₀ g).toNormalization ≫ f₀.normalizationPullback g := by
    apply pullback.hom_ext
    · rw [hL1]
      simp only [Category.assoc]
      rw [Scheme.Hom.toNormalization_normalizationPullback_fst, ← Category.assoc, hs1,
        Category.id_comp]
    · rw [hL2]
      simp only [Category.assoc]
      rw [Scheme.Hom.normalizationPullback_snd, Scheme.Hom.toNormalization_fromNormalization,
        hs2]
  have : IsIso L := by rw [hL]; infer_instance
  exact IsPullback.of_iso_pullback ⟨hcomm⟩ (asIso L) hL1 hL2

variable {Λ : Type} [CommRing Λ] {k : Type u} [Field k] [Fintype k] {Z W : Scheme.{u}}
  (fW : W ⟶ Spec (.of k)) [LocallyOfFiniteType fW] [QuasiCompact fW] [IsSeparated fW]
  (jW : CompactificationOf (Over.mk fW)) (kbar : Type u) [Field kbar] [Algebra k kbar]

/-- **`Hⁱ_c(Z_k̄, K) ≅ Hⁱ_c(W_k̄, φ_* K)`** for a finite morphism `φ : Z ⟶ W` (`Z` reduced) and any
compactification `jZ` of `Z`, `jW` of `W`, for a complex `K` of torsion sheaves. -/
theorem exists_compactSupportCohomologyGroupIso_directImage
    (φ : Z ⟶ W) [IsFinite φ] [IsReduced Z]
    (fZ : Z ⟶ Spec (.of k)) (hf : fZ = φ ≫ fW) (jZ : CompactificationOf (Over.mk fZ))
    (K : CochainComplex.Plus (EtaleModules.{u, 0} Λ Z))
    (hK : ∀ n, ∃ m : ℕ, 0 < m ∧ m • 𝟙 (K.obj.X n) = 0) (i : ℤ) :
    Nonempty (compactSupportFrobeniusCohomologyGroup.{u, 0} Λ fZ jZ kbar K i ≅
      compactSupportFrobeniusCohomologyGroup.{u, 0} Λ fW jW kbar
        ((etaleModuleDirectImage.{u, 0} Λ φ).mapCochainComplexPlus.obj K) i) := by
  subst hf
  have : LocallyOfFiniteType φ :=
    ((IsFinite.iff_isIntegralHom_and_locallyOfFiniteType φ).mp ‹_›).2
  obtain ⟨jZ', φb, hφb, hcomp, ⟨sq⟩⟩ := exists_integralCompactification fW jW φ _ rfl
  have := hφb
  let m := IsCofiltered.min jZ jZ'
  let e₁ := compactSupportFrobeniusCohomologyHomIso Λ _ (IsCofiltered.minToLeft jZ jZ') kbar K hK
  let e₂ := compactSupportFrobeniusCohomologyHomIso Λ _ (IsCofiltered.minToRight jZ jZ') kbar K hK
  let e₃ := compactSupportFrobeniusCohomologyIntegralIso Λ fW jW _ jZ' φ φb hcomp sq kbar K
  exact ⟨(DerivedCategory.Plus.homologyFunctor (ModuleCat.{u + 1} Λ) i).mapIso
    (e₁.symm ≪≫ e₂ ≪≫ e₃)⟩

/-- Direct image of the constant sheaf along `e ≫ π` for an isomorphism `e : Z ≅ V` and a Galois
covering `π : V → U` is the restriction of scalars of the descent sheaf of `A[H]`. -/
noncomputable def directImage_constantSheaf_iso_regularDescent (A : Type) [CommRing A]
    {U : Scheme.{u}} {H : Type} [Group H] [Fintype H] (G : EtaleGaloisCovering U H)
    {Z : Scheme.{u}} (e : Z ≅ G.cover.left) :
    (etaleModuleDirectImage.{u, 0} A (e.hom ≫ G.cover.hom)).obj
        (etaleModuleConstantSheaf A (uliftCoefficientModule.{u} A) Z) ≅
      G.regularDescentRestrictScalars (A := A) :=
  ((etaleModuleDirectImageComp.{u, 0} A e.hom G.cover.hom (e.hom ≫ G.cover.hom) rfl).app _).symm ≪≫
    (etaleModuleDirectImage.{u, 0} A G.cover.hom).mapIso
      (((etaleModuleDirectImageIsoInverseImageOfIsIso A e.hom).app _).symm ≪≫
        (TorsionModules.etaleModuleInverseImageConstantIso.{u, 0} A (inv e.hom)).app
          (uliftCoefficientModule.{u} A)) ≪≫
    (etaleModuleDirectImage.{u, 0} A G.cover.hom).mapIso
      (smallEtaleConstantSheafIsoLocallyConstantMapsModule.{u, 0} A G.cover.left
        (uliftCoefficientModule.{u} A)) ≪≫
    (G.regularDescentRestrictScalarsIso (A := A)).symm

end DirichletWeylBound.CharSum
