module

public import Mathlib
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactlySupportedCohomologyUnbounded
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.ExtensionTorsor
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FiniteLocallyConstant.GaloisTrivializationExists
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.LocallyConstantDevissage
public import StacksFrontier.AlgebraicGeometry.ProjPolyChart.Smooth
public import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Normal
public import StacksFrontier.AlgebraicGeometry.Curves.InseparableGenusChangeCurveDimension
public import StacksFrontier.AlgebraicGeometry.Curves.InseparableGenusChangeProjection

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Sections of the Kummer sheaves over irreducible étale schemes

Numerical (dimension) consequences of `π_*Λ ≅ Λ ⊞ L`, used for the sheaf-theoretic core of the
purity argument for Kummer sheaves.
-/

@[expose] public section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry Stacks.EtaleCohomology

namespace ChowlaDraft.KummerCore

variable {X : Scheme.{u}} (ℓ : ℕ) [Fact ℓ.Prime]

/-- The sections of the constant sheaf `ℤ/ℓ` over an irreducible étale `X`-scheme are `ℤ/ℓ`. -/
noncomputable def unitSectionsEquiv (T : X.Etale) [IrreducibleSpace T.left] :
    ULift.{u + 1} (ZMod ℓ) ≃ₗ[ZMod ℓ] ((ExtensionTorsor.unitSheaf (X := X) ℓ).obj.obj (op T)) :=
  LinearEquiv.ofBijective
    ((toSheafify X.smallEtaleTopology ((Functor.const X.Etaleᵒᵖ).obj
      (ModuleCat.of (ZMod ℓ) (ULift.{u + 1} (ZMod ℓ))))).app (op T)).hom
    (Scheme.bijective_toSheafify_const_app_of_irreducibleSpace (ZMod ℓ) _ T)

/-- Sections of the constant sheaf `Λ = ℤ/ℓ` over an irreducible étale `X`-scheme `T` form a free
`ℤ/ℓ`-module of rank one (they are the locally constant functions on the connected space `T`). -/
theorem finrank_unit_sections (T : X.Etale) [IrreducibleSpace T.left] :
    Module.Finite (ZMod ℓ) ((ExtensionTorsor.unitSheaf (X := X) ℓ).obj.obj (op T)) ∧
    Module.finrank (ZMod ℓ) ((ExtensionTorsor.unitSheaf (X := X) ℓ).obj.obj (op T)) = 1 := by
  have e := unitSectionsEquiv (X := X) ℓ T
  haveI : Module.Finite (ZMod ℓ) (ULift.{u + 1} (ZMod ℓ)) :=
    Module.Finite.equiv (ULift.moduleEquiv (R := ZMod ℓ)).symm
  refine ⟨Module.Finite.equiv e, ?_⟩
  rw [← e.finrank_eq]
  rw [(ULift.moduleEquiv (R := ZMod ℓ)).finrank_eq]
  simp


section Biprod

universe v w r

variable {C : Type v} [Category.{w} C] {J : GrothendieckTopology C} {R : Type r} [Ring R]
  [HasWeakSheafify J (ModuleCat.{max v w r} R)]

/-- Sections of a biproduct of sheaves of modules are the product of the sections. -/
noncomputable def sectionsBiprodEquiv (A B : Sheaf J (ModuleCat.{max v w r} R)) (T : C) :
    (A ⊞ B).obj.obj (op T) ≃ₗ[R] A.obj.obj (op T) × B.obj.obj (op T) :=
  let G : Sheaf J (ModuleCat.{max v w r} R) ⥤ ModuleCat.{max v w r} R :=
    sheafToPresheaf J _ ⋙ (evaluation Cᵒᵖ (ModuleCat.{max v w r} R)).obj (op T)
  haveI : G.Additive := by dsimp [G]; infer_instance
  haveI : PreservesBinaryBiproducts G := preservesBinaryBiproducts_of_preservesBiproducts G
  (G.mapBiprod A B).toLinearEquiv.trans (ModuleCat.biprodIsoProd _ _).toLinearEquiv

end Biprod


section Numerics

variable {k : Type*} [Field k] {FS AS LS FT AT LT : Type*}
  [AddCommGroup FS] [Module k FS] [AddCommGroup AS] [Module k AS] [AddCommGroup LS] [Module k LS]
  [AddCommGroup FT] [Module k FT] [AddCommGroup AT] [Module k AT] [AddCommGroup LT] [Module k LT]

/-- **Dimension count.**  If `F(S) = A(S) ⊕ L(S)` has dimension one and `A(S)` has dimension one,
then `L(S) = 0`; hence `L(T) = 0` for any `T` with `L(S) ↠ L(T)`, so `F(T) = A(T) ⊕ L(T)` with
`A(T)` of dimension one is of dimension one and cannot contain two independent vectors. -/
theorem false_of_dimension_count (eS : FS ≃ₗ[k] AS × LS) (eT : FT ≃ₗ[k] AT × LT)
    (hFS : Module.Finite k FS) (hFS1 : Module.finrank k FS = 1)
    (hAS : Module.Finite k AS) (hAS1 : Module.finrank k AS = 1)
    (hAT : Module.Finite k AT) (hAT1 : Module.finrank k AT = 1)
    (f : LS → LT) (hf : Function.Surjective f)
    (a b : FT) (hab : LinearIndependent k ![a, b]) : False := by
  haveI : Module.Finite k (AS × LS) := Module.Finite.equiv eS
  haveI : Module.Finite k LS := Module.Finite.of_surjective (LinearMap.snd k AS LS)
    (LinearMap.snd_surjective)
  have h1 : Module.finrank k (AS × LS) = 1 := by rw [← eS.finrank_eq, hFS1]
  rw [Module.finrank_prod, hAS1] at h1
  have h0 : Module.finrank k LS = 0 := by omega
  haveI : Subsingleton LS := Module.finrank_zero_iff.1 h0
  haveI : Subsingleton LT := hf.subsingleton
  haveI : Module.Finite k FT := by
    haveI : Module.Finite k (AT × LT) := inferInstance
    exact Module.Finite.equiv eT.symm
  have h2 : Module.finrank k FT = 1 := by
    rw [eT.finrank_eq, Module.finrank_prod, hAT1, Module.finrank_zero_of_subsingleton]
  have := hab.fintype_card_le_finrank
  simp [h2] at this

end Numerics


section Sheaf

variable {U Y0 : Scheme.{u}} (π : Y0 ⟶ U) [Etale π]

/-- Sections of an isomorphic pair of sheaves are linearly equivalent. -/
noncomputable def sectionsEquivOfIso {J : GrothendieckTopology X.Etale}
    {A B : Sheaf J (ModuleCat.{u + 1} (ZMod ℓ))} (e : A ≅ B) (T : X.Etale) :
    A.obj.obj (op T) ≃ₗ[ZMod ℓ] B.obj.obj (op T) :=
  (((sheafToPresheaf J _).mapIso e).app (op T)).toLinearEquiv

/-- **Sheaf-level dimension count.**  Suppose `π_*Λ ≅ Λ ⊞ L` on the small étale site of `U`.
Let `k : T ⟶ S` be a morphism of étale `U`-schemes with `S` and `S ×_U Y₀` irreducible, `T`
irreducible and `L(S) → L(T)` surjective.  Then `π_*Λ(T) = Λ(T ×_U Y₀)` has no two linearly
independent elements. -/
theorem false_of_linearIndependent_pair (L : EtaleModules.{u, 0} (ZMod ℓ) U)
    (e : (etaleModuleDirectImage.{u, 0} (ZMod ℓ) π).obj (ExtensionTorsor.unitSheaf (X := Y0) ℓ) ≅
      ExtensionTorsor.unitSheaf (X := U) ℓ ⊞ L)
    (S T : U.Etale) (k : T ⟶ S) [IrreducibleSpace S.left] [IrreducibleSpace T.left]
    [IrreducibleSpace ((smallEtaleBaseChange π).obj S).left]
    (hk : Function.Surjective (L.obj.map k.op))
    (a b : ((etaleModuleDirectImage.{u, 0} (ZMod ℓ) π).obj
      (ExtensionTorsor.unitSheaf (X := Y0) ℓ)).obj.obj (op T))
    (hab : LinearIndependent (ZMod ℓ) ![a, b]) : False := by
  let F := (etaleModuleDirectImage.{u, 0} (ZMod ℓ) π).obj (ExtensionTorsor.unitSheaf (X := Y0) ℓ)
  let eS : F.obj.obj (op S) ≃ₗ[ZMod ℓ] _ :=
    (sectionsEquivOfIso ℓ e S).trans (sectionsBiprodEquiv _ _ S)
  let eT : F.obj.obj (op T) ≃ₗ[ZMod ℓ] _ :=
    (sectionsEquivOfIso ℓ e T).trans (sectionsBiprodEquiv _ _ T)
  obtain ⟨hFS, hFS1⟩ := finrank_unit_sections (X := Y0) ℓ ((smallEtaleBaseChange π).obj S)
  obtain ⟨hAS, hAS1⟩ := finrank_unit_sections (X := U) ℓ S
  obtain ⟨hAT, hAT1⟩ := finrank_unit_sections (X := U) ℓ T
  exact false_of_dimension_count eS eT hFS hFS1 hAS hAS1 hAT hAT1 _ hk a b hab

end Sheaf


section Transfer

variable {U V : Scheme.{u}} (j : U ⟶ V) [IsOpenImmersion j]

/-- If `M` becomes constant on an irreducible étale `V`-scheme `W`, and `j^*M ≅ L`, then for
irreducible étale `U`-schemes `T ⟶ S` mapping to `W`, the restriction `L(S) → L(T)` is bijective. -/
theorem bijective_restriction_of_constant (ℓ : ℕ) [Fact ℓ.Prime]
    (M : EtaleModules.{u, 0} (ZMod ℓ) V) (L : EtaleModules.{u, 0} (ZMod ℓ) U)
    (eML : (etaleModuleRestriction.{u, 0} (ZMod ℓ) j).obj M ≅ L)
    (W : V.Etale) [IrreducibleSpace W.left] [Etale W.hom]
    (N : ModuleCat.{u + 1} (ZMod ℓ))
    (hN : (constantSheaf (V.smallEtaleTopology.over W) (ModuleCat.{u + 1} (ZMod ℓ))).obj N ≅
      (V.smallEtaleTopology.overPullback (ModuleCat.{u + 1} (ZMod ℓ)) W).obj M)
    (S T : U.Etale) (k : T ⟶ S) [IrreducibleSpace S.left] [IrreducibleSpace T.left]
    (fS : S.left ⟶ W.left) (hfS : fS ≫ W.hom = S.hom ≫ j) :
    Function.Bijective (L.obj.map k.op) := by
  let S' : V.Etale := (Scheme.Etale.smallEtaleCompose j).obj S
  let T' : V.Etale := (Scheme.Etale.smallEtaleCompose j).obj T
  let k' : T' ⟶ S' := (Scheme.Etale.smallEtaleCompose j).map k
  let φS : S' ⟶ W := MorphismProperty.Over.homMk (P := (@Etale : MorphismProperty Scheme.{u}))
    (Q := ⊤) fS hfS trivial
  have : IrreducibleSpace S'.left := ‹IrreducibleSpace S.left›
  have : IrreducibleSpace T'.left := ‹IrreducibleSpace T.left›
  have h1 : Function.Bijective (M.obj.map φS.op) :=
    AlgebraicGeometry.bijective_map_of_iso_constantSheaf hN φS
  have h2 : Function.Bijective (M.obj.map (k' ≫ φS).op) :=
    AlgebraicGeometry.bijective_map_of_iso_constantSheaf hN (k' ≫ φS)
  have h3 : Function.Bijective (M.obj.map k'.op) := by
    have : M.obj.map (k' ≫ φS).op = ConcreteCategory.hom (M.obj.map k'.op) ∘
        ConcreteCategory.hom (M.obj.map φS.op) := by
      rw [op_comp, Functor.map_comp]; rfl
    rw [this] at h2
    exact (Function.Bijective.of_comp_iff _ h1).1 h2
  have hS : Function.Bijective (eML.hom.hom.app (op S)) :=
    (ConcreteCategory.isIso_iff_bijective _).1 inferInstance
  have hT : Function.Bijective (eML.hom.hom.app (op T)) :=
    (ConcreteCategory.isIso_iff_bijective _).1 inferInstance
  have hnat := eML.hom.hom.naturality k.op
  have h4 : Function.Bijective (ConcreteCategory.hom (L.obj.map k.op) ∘
      ConcreteCategory.hom (eML.hom.hom.app (op S))) := by
    have : ConcreteCategory.hom (L.obj.map k.op) ∘
      ConcreteCategory.hom (eML.hom.hom.app (op S)) =
      ConcreteCategory.hom (eML.hom.hom.app (op T)) ∘ ConcreteCategory.hom (M.obj.map k'.op) := by
      funext x
      exact (ConcreteCategory.congr_hom hnat x).symm
    rw [this]
    exact hT.comp h3
  exact (Function.Bijective.of_comp_iff _ hS).1 h4

end Transfer

end ChowlaDraft.KummerCore
