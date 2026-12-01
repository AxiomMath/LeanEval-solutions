module

public import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.PR2Assembly
public import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.FlatOverField
public import StacksFrontier.AlgebraicGeometry.Varieties.Kunneth
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SitePointStalkTensorSheafify
public import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.StalkTensorAux
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SeparablyClosedFieldCohomology
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.CompactSupportLeray
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Kunneth.TensorBaseChangeOverFieldFiniteType
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Kunneth.EtaleCoefficientsAbelian

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Künneth vanishing

If `Rf_! L = 0` in `D⁺(S)` then `Rf'_!(f'⁻¹ L ⊗ g'⁻¹ B) = 0` in `D⁺(Y)` for every `B` on `Y`
(base change + projection formula, `ZMod ℓ`-coefficients), and an object of `D⁺(Spec k)`
(`k` separably closed) whose `RΓ` has no cohomology is zero.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
  MonoidalCategory

universe u

namespace ChowlaDraft
namespace PR2

attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory
  isMonoidal_W_etaleModules etaleModuleInverseImage_preservesFiniteLimits
  etaleModuleInverseImage_preservesFiniteColimits

/-- An object of `D⁺` all of whose homology objects vanish is zero. -/
theorem isZero_of_isZero_homologyFunctor {A : Type*} [Category A] [Abelian A]
    (K : DerivedCategory.Plus A)
    (h : ∀ n : ℤ, IsZero ((DerivedCategory.Plus.homologyFunctor A n).obj K)) : IsZero K := by
  have : IsIso (0 : K ⟶ K) := by
    rw [DerivedCategory.Plus.isIso_iff]
    intro n
    rw [Functor.map_zero]
    exact (h n).isIso (h n) _
  rw [IsZero.iff_id_eq_zero]
  have h0 := IsIso.inv_hom_id (0 : K ⟶ K)
  rw [Limits.comp_zero] at h0
  exact h0.symm

/-- An object of `D⁺(Spec k)`, `k` separably closed, whose `RΓ` has zero cohomology is zero. -/
theorem isZero_of_isZero_homology_derivedGlobalSections {k : Type u} [Field k] [IsSepClosed k]
    {ℓ : ℕ} [Fact ℓ.Prime]
    (K : DerivedCategory.Plus (EtaleModules.{u, 0} (ZMod ℓ) (Spec (.of k))))
    (h : ∀ n : ℤ, IsZero ((DerivedCategory.Plus.homologyFunctor (ModuleCat.{u + 1} (ZMod ℓ)) n).obj
      ((etaleModuleDerivedGlobalSections.{u, 0} (ZMod ℓ) (Spec (.of k))).obj K))) : IsZero K := by
  haveI := isEquivalence_etaleModuleGlobalSections_of_isSepClosed (ZMod ℓ) k
  refine isZero_of_isZero_homologyFunctor K fun n => ?_
  have e := etaleModuleDerivedGlobalSectionsHomologyIsoOfIsSepClosed k (ZMod ℓ) K n
  exact IsZero.of_full_of_faithful_of_isZero
    (etaleModuleGlobalSections.{u, 0} (ZMod ℓ) (Spec (.of k))) _ ((h n).of_iso e.symm)

variable {ℓ : ℕ} [Fact ℓ.Prime]

/-- **Künneth vanishing, derived form.** For a cartesian square `X ×_S Y`, if `Rf_! L = 0` then
`Rf'_!(f'⁻¹ L ⊗ g'⁻¹ B) = 0` in `D⁺(Y)` for every `B` on `Y`, `f' = pullback.snd f g`. -/
theorem isZero_derivedLowerShriek_snd_tensor {S X Y : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)
    [CompactSpace Y] [QuasiSeparatedSpace Y]
    [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    [IsSeparated (pullback.snd f g)] [LocallyOfFiniteType (pullback.snd f g)]
    [QuasiCompact (pullback.snd f g)]
    (j : CompactificationOf (Over.mk f)) (jf : CompactificationOf (Over.mk (pullback.snd f g)))
    (L : EtaleModules.{u, 0} (ZMod ℓ) X) (B : EtaleModules.{u, 0} (ZMod ℓ) Y)
    (hL : IsZero ((derivedLowerShriek.{u, 0} f j (ZMod ℓ)).obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj L))) :
    IsZero ((derivedLowerShriek.{u, 0} (pullback.snd f g) jf (ZMod ℓ)).obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj
        (((etaleModuleTensor.{u, 0} (ZMod ℓ) (pullback f g)).obj
          ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) (pullback.fst f g)).obj L)).obj
          ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) (pullback.snd f g)).obj B)))) := by
  let sq : IsPullback (pullback.fst f g) (pullback.snd f g) f g := IsPullback.of_hasPullback f g
  have hB := isExactTensorRight_zmod (ℓ := ℓ) B
  have hB' := isExactTensorRight_zmod (ℓ := ℓ)
    ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) (pullback.snd f g)).obj B)
  obtain ⟨P⟩ := ChowlaDraft.PR2.nonempty_derivedLowerShriek_tensorRight_obj_iso (ℓ := ℓ) (pullback.snd f g) jf
    B hB hB' _
  let A := (etaleModuleInverseImage.{u, 0} (ZMod ℓ) (pullback.fst f g)).obj L
  let N := (etaleModuleInverseImage.{u, 0} (ZMod ℓ) (pullback.snd f g)).obj B
  -- `single (A ⊗ N) ≅ (- ⊗ N) (single A)`
  haveI := hB'.1; haveI := hB'.2.1; haveI := hB'.2.2
  let e₁ : DerivedCategory.Plus.ι.obj ((tensorRight N).mapDerivedCategoryPlus.obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj A)) ≅
      DerivedCategory.Plus.ι.obj ((DerivedCategory.Plus.singleFunctor _ 0).obj
        ((tensorRight N).obj A)) :=
    ((tensorRight N).mapDerivedCategorySingleFunctor 0).app A
  let t := DerivedCategory.Plus.ι.preimageIso e₁
  -- `fst⁻¹ (single L) ≅ single A`
  let e₂ : DerivedCategory.Plus.ι.obj ((etaleModuleInverseImage.{u, 0} (ZMod ℓ)
        (pullback.fst f g)).mapDerivedCategoryPlus.obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj L)) ≅
      DerivedCategory.Plus.ι.obj ((DerivedCategory.Plus.singleFunctor _ 0).obj A) :=
    ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) (pullback.fst f g)).mapDerivedCategorySingleFunctor
      0).app L
  let t₂ := DerivedCategory.Plus.ι.preimageIso e₂
  -- base change
  let bc := isoOfIsTorsionPlusι (derivedLowerShriekBaseChangeIso (ZMod ℓ) sq j)
  let ci := isoOfIsTorsionPlusι (derivedLowerShriekCompactificationIso (pullback.snd f g)
    (j.baseChange sq) jf (ZMod ℓ))
  have h1 : IsZero ((etaleModuleDerivedInverseImagePlus.{u, 0} (ZMod ℓ) g).obj
      ((derivedLowerShriek.{u, 0} f j (ZMod ℓ)).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj L))) :=
    Functor.map_isZero _ hL
  have h2 : IsZero ((derivedLowerShriek.{u, 0} (pullback.snd f g) jf (ZMod ℓ)).obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj A)) :=
    ((h1.of_iso (bc.app _).symm).of_iso (ci.app _).symm).of_iso
      ((derivedLowerShriek.{u, 0} (pullback.snd f g) jf (ZMod ℓ)).mapIso t₂.symm)
  haveI := additive_etaleModuleDerivedTensorRight (ℓ := ℓ) B hB
  have h3 : IsZero ((etaleModuleDerivedTensorRight (ZMod ℓ) B hB).obj
      ((derivedLowerShriek.{u, 0} (pullback.snd f g) jf (ZMod ℓ)).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj A))) :=
    Functor.map_isZero _ h2
  exact (h3.of_iso P).of_iso
    ((derivedLowerShriek.{u, 0} (pullback.snd f g) jf (ZMod ℓ)).mapIso t.symm)


open MvPolynomial in
/-- **Künneth vanishing for `𝔾_m ×_k U_G`**: if `H_c(𝔾_m, L_{x₀}) = 0` in all degrees then
`H_c(𝔾_m ×_k U_G, pr₁⁻¹ L_{x₀} ⊗ pr₂⁻¹ B) = 0` for every `B` on `U_G`. -/
theorem subsingleton_Hc_pullback_kummer_tensor {k : Type u} [Field k] [IsAlgClosed k]
    (hk : ringChar k ≠ 2)
    (h : ∀ j : ℤ, Subsingleton (Kummer.Hc k ℓ (X 0 : MvPolynomial (Fin 1) k) hk j))
    {n : ℕ} (G : MvPolynomial (Fin n) k)
    (j : CompactificationOf (Over.mk (pullback.snd
      (Kummer.toSpec (X 0 : MvPolynomial (Fin 1) k)) (Kummer.toSpec G) ≫ Kummer.toSpec G)))
    (B : EtaleModules.{u, 0} (ZMod ℓ) (Kummer.U k G)) (i : ℤ) :
    Subsingleton ((compactlySupportedCohomologyGroup k
      (pullback.snd (Kummer.toSpec (X 0 : MvPolynomial (Fin 1) k)) (Kummer.toSpec G) ≫
        Kummer.toSpec G) j (ZMod ℓ) i).obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj
        (((etaleModuleTensor.{u, 0} (ZMod ℓ)
            (pullback (Kummer.toSpec (X 0 : MvPolynomial (Fin 1) k)) (Kummer.toSpec G))).obj
          ((etaleModuleInverseImage.{u, 0} (ZMod ℓ)
            (pullback.fst
              (Kummer.toSpec (X 0 : MvPolynomial (Fin 1) k)) (Kummer.toSpec G))).obj
              (Kummer.kummerSheaf k ℓ (X 0 : MvPolynomial (Fin 1) k) hk))).obj
          ((etaleModuleInverseImage.{u, 0} (ZMod ℓ)
            (pullback.snd
              (Kummer.toSpec (X 0 : MvPolynomial (Fin 1) k)) (Kummer.toSpec G))).obj B)))) := by
  obtain ⟨jf⟩ := hasCompactification_of_compactSpace_quasiSeparatedSpace
    (pullback.snd (Kummer.toSpec (X 0 : MvPolynomial (Fin 1) k)) (Kummer.toSpec G))
  have hL : IsZero ((derivedLowerShriek.{u, 0}
      (Kummer.toSpec (X 0 : MvPolynomial (Fin 1) k))
      (Kummer.compactification k (X 0 : MvPolynomial (Fin 1) k)) (ZMod ℓ)).obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj
        (Kummer.kummerSheaf k ℓ (X 0 : MvPolynomial (Fin 1) k) hk))) :=
    isZero_of_isZero_homology_derivedGlobalSections _ fun n =>
      ModuleCat.isZero_iff_subsingleton.2 (h n)
  have hz := isZero_derivedLowerShriek_snd_tensor (ℓ := ℓ)
    (Kummer.toSpec (X 0 : MvPolynomial (Fin 1) k)) (Kummer.toSpec G)
    (Kummer.compactification k (X 0 : MvPolynomial (Fin 1) k)) jf
    (Kummer.kummerSheaf k ℓ (X 0 : MvPolynomial (Fin 1) k) hk) B hL
  have hK : isTorsionPlus.{u, 0} (ZMod ℓ)
      (pullback (Kummer.toSpec (X 0 : MvPolynomial (Fin 1) k)) (Kummer.toSpec G))
      ((DerivedCategory.Plus.singleFunctor _ 0).obj
        (((etaleModuleTensor.{u, 0} (ZMod ℓ)
            (pullback (Kummer.toSpec (X 0 : MvPolynomial (Fin 1) k)) (Kummer.toSpec G))).obj
          ((etaleModuleInverseImage.{u, 0} (ZMod ℓ)
            (pullback.fst
              (Kummer.toSpec (X 0 : MvPolynomial (Fin 1) k)) (Kummer.toSpec G))).obj
              (Kummer.kummerSheaf k ℓ (X 0 : MvPolynomial (Fin 1) k) hk))).obj
          ((etaleModuleInverseImage.{u, 0} (ZMod ℓ)
            (pullback.snd
              (Kummer.toSpec (X 0 : MvPolynomial (Fin 1) k)) (Kummer.toSpec G))).obj B))) :=
    fun _ => isTorsionEtaleModule_of_natCast_eq_zero (ZMod ℓ) ℓ (Fact.out : ℓ.Prime).pos
      (ZMod.natCast_self ℓ) _
  let Lr := (compactlySupportedCohomologyGroupLerayIso k
    (pullback.snd (Kummer.toSpec (X 0 : MvPolynomial (Fin 1) k)) (Kummer.toSpec G))
    (Kummer.toSpec G) jf (Kummer.compactification k G) j (ZMod ℓ) i).app ⟨_, hK⟩
  have hz0 := Functor.map_isZero (derivedLowerShriek.{u, 0} (Kummer.toSpec G)
    (Kummer.compactification k G) (ZMod ℓ)) hz
  haveI := isEquivalence_etaleModuleGlobalSections_of_isSepClosed (ZMod ℓ) k
  have hz1 : IsZero ((etaleModuleDerivedGlobalSections.{u, 0} (ZMod ℓ) (Spec (.of k))).obj _) :=
    (Functor.map_isZero (etaleModuleGlobalSections.{u, 0} (ZMod ℓ)
      (Spec (.of k))).mapDerivedCategoryPlus hz0).of_iso
      ((etaleModuleGlobalSections.{u, 0} (ZMod ℓ)
        (Spec (.of k))).rightDerivedFunctorPlusIsoMapDerivedCategoryPlus.app _)
  have hz2 := Functor.map_isZero (DerivedCategory.Plus.homologyFunctor
    (ModuleCat.{u + 1} (ZMod ℓ)) i) hz1
  exact (ModuleCat.isZero_iff_subsingleton.1 (hz2.of_iso Lr))

end PR2
end ChowlaDraft

/-! ### Künneth for `R(id × j')_*` (Stacks 0F1N): stalk vanishing -/

namespace Stacks.EtaleCohomology.EtaleCoefficients

attribute [local instance] HasDerivedCategory.standard

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

/-- The object `M` of `D(X_étale, Λ)` has acyclic stalks at the geometric point `x`: the
stalk of every cohomology sheaf of the underlying complex of abelian sheaves vanishes. -/
def HomologyStalkZero (Λ : Type (u + 1)) [CommRing Λ] {X : Scheme.{u}} {Ω : Type u} [Field Ω]
    [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X) (M : DerivedModules Λ X) : Prop :=
  ∀ n : ℤ, IsZero ((smallEtaleStalkAb x).obj
    ((DerivedCategory.homologyFunctor _ n).obj ((forgetDerived Λ X).obj M)))

/-- Acyclicity of the stalk at a geometric point is invariant under isomorphism in the derived category of `Λ̲`-modules. -/
theorem HomologyStalkZero.of_iso {Λ : Type (u + 1)} [CommRing Λ] {X : Scheme.{u}} {Ω : Type u}
    [Field Ω] [IsSepClosed Ω] {x : Spec (.of Ω) ⟶ X} {M M' : DerivedModules Λ X}
    (h : HomologyStalkZero Λ x M) (e : M ≅ M') : HomologyStalkZero Λ x M' := fun n =>
  (h n).of_iso ((smallEtaleStalkAb x).mapIso
    ((DerivedCategory.homologyFunctor _ n).mapIso ((forgetDerived Λ X).mapIso e))).symm

/-- Stalk acyclicity is stable under inverse image:
if `(f ∘ x)` has acyclic stalk for `K` then `x` has acyclic stalk for `f⁻¹K`
(the stalk of `f⁻¹ K` at `x` is the stalk of `K` at `f x`). -/
theorem HomologyStalkZero.pullback {m : ℕ} {X Y : Scheme.{u}}
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (f : X ⟶ Y) (x : Spec (.of Ω) ⟶ X)
    (K : DerivedModules (ULift.{u + 1} (ZMod m)) Y)
    (h : HomologyStalkZero (ULift.{u + 1} (ZMod m)) (x ≫ f) K) :
    HomologyStalkZero (ULift.{u + 1} (ZMod m)) x ((pullback (ULift.{u + 1} (ZMod m)) f).obj K) := by
  intro n
  have e1 := (DerivedCategory.homologyFunctor _ n).mapIso ((pullbackForgetIso m f).app K)
  have e2 := (((smallEtalePullbackAb f).mapDerivedCategoryHomologyIso n).app
    ((forgetDerived (ULift.{u + 1} (ZMod m)) Y).obj K))
  have e3 := (smallEtalePullbackStalkAbIso f x).app
    ((DerivedCategory.homologyFunctor _ n).obj ((forgetDerived (ULift.{u + 1} (ZMod m)) Y).obj K))
  exact (h n).of_iso (((smallEtaleStalkAb x).mapIso (e1 ≪≫ e2)).trans e3)

/-- Over `Λ = ℤ/ℓ` (a field), every complex of sheaves of
`Λ̲`-modules on `X_étale` is K-flat: by the stalk criterion `kFlat_of_stalks` (Stacks 0DEN (2),
`Stacks.SheafOfModules.SitePointStalkSheafify.kFlat_of_stalks`) it suffices that every complex of
vector spaces over the field `Λ` (the stalk of `Λ̲`) is K-flat. -/
theorem isKFlat_of_field {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{u}}
    (K : CochainComplex (SheafOfModules.{u + 1}
      (Stacks.SheafOfModules.Tensor.ringSheaf (ringedTopos (ULift.{u + 1} (ZMod ℓ)) X).O)) ℤ) :
    Stacks.SheafOfModules.IsKFlat (ringedTopos (ULift.{u + 1} (ZMod ℓ)) X).O K := by
  haveI : GrothendieckTopology.HasEnoughPoints.{u + 1} X.smallEtaleTopology :=
    Scheme.hasEnoughPoints_smallEtaleTopology.{0, u} X
  obtain ⟨P, -, hP⟩ := GrothendieckTopology.HasEnoughPoints.exists_objectProperty
    X.smallEtaleTopology
  have hP' : (ObjectProperty.ofObj (Subtype.val : Subtype P → _)).IsConservativeFamilyOfPoints := by
    rwa [ObjectProperty.ofObj_subtypeVal]
  have hP'' := ChowlaDraft.PR2.isConservativeFamilyOfPoints_map_equivalence.{u + 1}
    (equiv X) X.smallEtaleTopology (topology X) _ hP'
  have hJ : (topology X).HasConservativeFamily.{u + 1} :=
    (GrothendieckTopology.hasConservativeFamily_iff_exists _).2 ⟨_, hP''⟩
  refine Stacks.SheafOfModules.SitePointStalkSheafify.kFlat_of_stalks.{u + 1}
    (ringedTopos (ULift.{u + 1} (ZMod ℓ)) X).O hJ K fun Ψ => ?_
  haveI hws : HasWeakSheafify (topology X) CommRingCat.{u + 1} :=
    Sheaf.hasWeakSheafifyCommRingCat.{u + 1, u + 1, 0} (topology X)
  let eS := ((Sites.constantSheafFiberNatIso.{u + 1} (D := CommRingCat.{u + 1})
      (J := topology X) Ψ).app
      (CommRingCat.of (ULift.{u + 1} (ZMod ℓ)))).commRingCatIsoToRingEquiv
  have hS := eS.toMulEquiv.isField (Field.toIsField (ULift.{u + 1} (ZMod ℓ)))
  letI : Field (Stacks.Sheaves.KFlatStalkCriterion.structureStalk
      (ringedTopos (ULift.{u + 1} (ZMod ℓ)) X).O Ψ) := hS.toField
  exact CochainComplex.Kunneth.kFlat_of_field _

/-- Stalk acyclicity of a totalized tensor product of complexes of
`Λ̲`-modules (`Λ = ℤ/ℓ`): if the stalk complex of `L` at `x` is acyclic then so is the stalk
complex of the total tensor complex `K ⊗ L` (stalks commute with the sheaf tensor product and
with totalization, then Künneth over the field `Λ`). -/
theorem homologyStalkZero_Q_tensorComplex {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{u}} {Ω : Type u}
    [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X)
    (K L : CochainComplex (SheafOfModules.{u + 1}
      (Stacks.SheafOfModules.Tensor.ringSheaf (ringedTopos (ULift.{u + 1} (ZMod ℓ)) X).O)) ℤ)
    (h : HomologyStalkZero (ULift.{u + 1} (ZMod ℓ)) x (DerivedCategory.Q.obj L)) :
    HomologyStalkZero (ULift.{u + 1} (ZMod ℓ)) x (DerivedCategory.Q.obj
      (((Stacks.SheafOfModules.Tensor.tensorComplex
        (ringedTopos (ULift.{u + 1} (ZMod ℓ)) X).O).obj K).obj L)) := by
  intro n
  have hL : (Stacks.Sheaves.KFlatStalkCriterion.stalkComplex.{u + 1}
      (ChowlaDraft.PR2.coeffO ℓ X) (ChowlaDraft.PR2.modelPoint x) L).Acyclic :=
    fun n => (ChowlaDraft.PR2.isZero_stalk_homology_Q_iff x ℓ L n).1 (h n)
  exact (ChowlaDraft.PR2.isZero_stalk_homology_Q_iff x ℓ _ n).2
    (ChowlaDraft.PR2.acyclic_stalkComplex_tensorComplex x ℓ K L hL n)

/-- Over `Λ = ℤ/ℓ` (a field), the derived tensor product with
anything of an object with acyclic stalks at `x` has acyclic stalks at `x`
(stalk of `E ⊗ᴸ K` is `E_x ⊗ᴸ K_x`, Künneth over the field `ℤ/ℓ`): every complex is K-flat
(`isKFlat_of_field`), so `⊗ᴸ` is the total tensor complex, computed on stalks
(`homologyStalkZero_Q_tensorComplex`). -/
theorem HomologyStalkZero.tensor {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{u}} {Ω : Type u}
    [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X)
    (E K : DerivedModules (ULift.{u + 1} (ZMod ℓ)) X)
    (h : HomologyStalkZero (ULift.{u + 1} (ZMod ℓ)) x K) :
    HomologyStalkZero (ULift.{u + 1} (ZMod ℓ)) x (((tensor _ X).obj E).obj K) := by
  let E' := DerivedCategory.Q.objPreimage E
  let K' := DerivedCategory.Q.objPreimage K
  let eE : DerivedCategory.Q.obj E' ≅ E := DerivedCategory.Q.objObjPreimageIso E
  let eK : DerivedCategory.Q.obj K' ≅ K := DerivedCategory.Q.objObjPreimageIso K
  have hK' : HomologyStalkZero (ULift.{u + 1} (ZMod ℓ)) x (DerivedCategory.Q.obj K') :=
    h.of_iso eK.symm
  have h2 := homologyStalkZero_Q_tensorComplex x E' K' hK'
  exact h2.of_iso (((Stacks.DerivedTensor.RingedSite.canonicalDerivedTensorProduct
    (ringedTopos (ULift.{u + 1} (ZMod ℓ)) X).O).comparison E' K' (isKFlat_of_field E')
      (isKFlat_of_field K')).symm ≪≫
    ((EtaleCoefficients.tensor (ULift.{u + 1} (ZMod ℓ)) X).mapIso eE).app (DerivedCategory.Q.obj K') ≪≫
    ((EtaleCoefficients.tensor (ULift.{u + 1} (ZMod ℓ)) X).obj E).mapIso eK)

/-- Degree `n` cohomology sheaf of `Rf_*(G[0])`, forgetting module structure, is `Rⁿf_*` of the
underlying abelian sheaf (for all `n : ℤ`, via `D⁺`). -/
noncomputable def homologyPushforwardSingleIso (Λ : Type (u + 1)) [CommRing Λ]
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    (G : SheafOfModules.{u + 1} (Stacks.EtaleCohomology.ProjectionFormulaConstant.etaleRing Λ X))
    (n : ℤ) :
    (DerivedCategory.homologyFunctor _ n).obj ((forgetDerived Λ Y).obj
      ((pushforward Λ f).obj ((DerivedCategory.singleFunctor _ 0).obj G))) ≅
      (((smallEtalePushforwardAb f).rightDerivedPlus n).obj ((etaleToSheaf Λ X).obj G)) :=
  (DerivedCategory.homologyFunctor _ n).mapIso ((forgetDerived Λ Y).mapIso
    ((pushforward Λ f).mapIso ((DerivedCategory.Plus.singleFunctorιIso _ 0).app G).symm)) ≪≫
  (DerivedCategory.homologyFunctor _ n).mapIso
    ((pushforwardForgetPlusIso Λ f).app ((DerivedCategory.Plus.singleFunctor _ 0).obj G)) ≪≫
  (DerivedCategory.Plus.homologyFunctor _ n).mapIso
    ((smallEtalePushforwardAb f).rightDerivedFunctorPlus.mapIso
      (((etaleToSheaf Λ X).mapDerivedCategoryPlusObjSingleIso G)))

/-- **Tensor of two sheaves placed in degree `0`** over `Λ = ℤ/ℓ` (a field): the derived tensor
product of `F[0]` and `G[0]` is `(F ⊗ G)[0]`, since `F ⊗ -` is exact (flatness over a field). -/
theorem nonempty_tensor_single_iso (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{u})
    (F G : SheafOfModules.{u + 1} (Stacks.SheafOfModules.Tensor.ringSheaf
      (ringedTopos (ULift.{u + 1} (ZMod ℓ)) X).O)) :
    Nonempty (((tensor (ULift.{u + 1} (ZMod ℓ)) X).obj
        ((DerivedCategory.singleFunctor _ 0).obj F)).obj ((DerivedCategory.singleFunctor _ 0).obj G) ≅
      (DerivedCategory.singleFunctor _ 0).obj
        (((Stacks.SheafOfModules.Tensor.sheafTensor
          (ringedTopos (ULift.{u + 1} (ZMod ℓ)) X).O).obj F).obj G)) := by
  set C := (DerivedCategory.singleFunctor _ 0).obj G with hC
  set T := ((tensor (ULift.{u + 1} (ZMod ℓ)) X).obj
        ((DerivedCategory.singleFunctor _ 0).obj F)).obj C with hT
  have hH : ∀ n : ℤ, (DerivedCategory.homologyFunctor _ n).obj T ≅
      ((Stacks.SheafOfModules.Tensor.sheafTensor
          (ringedTopos (ULift.{u + 1} (ZMod ℓ)) X).O).obj F).obj
        ((DerivedCategory.homologyFunctor _ n).obj C) := fun n =>
    (singleFunctorTensorHomologyIso ℓ C n).app F
  have hC0 : ∀ n : ℤ, n ≠ 0 → IsZero ((DerivedCategory.homologyFunctor _ n).obj C) := by
    intro n hn
    rcases lt_or_gt_of_ne hn with h | h
    · exact DerivedCategory.isZero_of_isGE C 0 n h
    · exact DerivedCategory.isZero_of_isLE C 0 n h
  have hT0 : ∀ n : ℤ, n ≠ 0 → IsZero ((DerivedCategory.homologyFunctor _ n).obj T) := by
    intro n hn
    exact Functor.map_isZero _ (hC0 n hn) |>.of_iso (hH n)
  haveI : T.IsGE 0 := (DerivedCategory.isGE_iff T 0).2 fun i hi => hT0 i hi.ne
  haveI : T.IsLE 0 := (DerivedCategory.isLE_iff T 0).2 fun i hi => hT0 i hi.ne'
  obtain ⟨Y, ⟨e⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE T 0
  have e1 : Y ≅ ((Stacks.SheafOfModules.Tensor.sheafTensor
          (ringedTopos (ULift.{u + 1} (ZMod ℓ)) X).O).obj F).obj G :=
    ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app Y).symm ≪≫
      (DerivedCategory.homologyFunctor _ 0).mapIso e.symm ≪≫ hH 0 ≪≫
      ((Stacks.SheafOfModules.Tensor.sheafTensor
          (ringedTopos (ULift.{u + 1} (ZMod ℓ)) X).O).obj F).mapIso
        ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app G)
  exact ⟨e ≪≫ (DerivedCategory.singleFunctor _ 0).mapIso e1⟩

/-- For a sheaf of `Λ̲`-modules `G` on `X` and `f : X ⟶ Y`,
the object `Rf_*(G[0])` of `D(Y_étale, Λ)` has acyclic stalks at `x` iff the stalks at `x` of all
the higher direct images `R^q f_*` (of the underlying abelian sheaf, on the small étale sites)
vanish. Via `pushforwardForgetPlusIso`. -/
theorem homologyStalkZero_pushforward_single_iff (Λ : Type (u + 1)) [CommRing Λ]
    {X Y : Scheme.{u}} (f : X ⟶ Y) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ Y)
    (G : SheafOfModules.{u + 1} (Stacks.EtaleCohomology.ProjectionFormulaConstant.etaleRing Λ X)) :
    HomologyStalkZero Λ x ((pushforward Λ f).obj ((DerivedCategory.singleFunctor _ 0).obj G)) ↔
      ∀ q : ℕ, IsZero ((smallEtaleStalkAb x).obj
        (((smallEtalePushforwardAb f).rightDerived q).obj ((etaleToSheaf Λ X).obj G))) := by
  have key : ∀ n : ℤ, ∀ q : ℕ, n = q →
      ((smallEtaleStalkAb x).obj ((DerivedCategory.homologyFunctor _ n).obj ((forgetDerived Λ Y).obj
        ((pushforward Λ f).obj ((DerivedCategory.singleFunctor _ 0).obj G)))) ≅
      (smallEtaleStalkAb x).obj
        (((smallEtalePushforwardAb f).rightDerived q).obj ((etaleToSheaf Λ X).obj G))) := by
    intro n q hq
    subst hq
    exact (smallEtaleStalkAb x).mapIso ((homologyPushforwardSingleIso Λ f G q) ≪≫
      ((Stacks.DerivedIndexing.rightDerivedIso (smallEtalePushforwardAb f) q).app _).symm)
  constructor
  · intro h q
    exact (h q).of_iso (key q q rfl).symm
  · intro h n
    rcases Int.eq_nat_or_neg n with ⟨q, rfl | rfl⟩
    · exact (h q).of_iso (key _ q rfl)
    · rcases Nat.eq_zero_or_pos q with rfl | hq
      · exact (h 0).of_iso (key _ 0 (by simp))
      · have hz := Functor.isZero_rightDerivedPlus_of_neg (smallEtalePushforwardAb f)
          ((etaleToSheaf Λ X).obj G) (-(q : ℤ)) (by omega)
        exact Functor.map_isZero (smallEtaleStalkAb x)
          (hz.of_iso (homologyPushforwardSingleIso Λ f G _))

/-- **Künneth for `R(id × j')_*` with an identity factor** (Stacks 0F1N). Let `K` be a field,
`ℓ` a prime invertible in `K`, `X₀ → Spec K`, `S → Spec K` of finite type, `j : W → S` an open
immersion of finite type `K`-schemes, `X' = X₀ ×_K S` and `h = id × j : X₀ ×_K W → X'`. Then
`Rh_*(p⁻¹ E ⊗ᴸ e⁻¹ A) ≅ p⁻¹E ⊗ᴸ f'⁻¹ Rj_*A` and so if `Rj_*A` has acyclic stalk at the image
of the geometric point `z` of `X'` in `S`, then `Rh_*(p⁻¹E ⊗ᴸ e⁻¹A)` has acyclic stalk at `z`. -/
theorem homologyStalkZero_pushforward_tensor_of_open (K : Type u) [Field K] (ℓ : ℕ) [Fact ℓ.Prime]
    (hℓ : IsUnit (ℓ : K)) {X₀ S W : Scheme.{u}} (sX : X₀ ⟶ Spec (.of K))
    (sS : S ⟶ Spec (.of K)) (j : W ⟶ S) [IsOpenImmersion j]
    [LocallyOfFiniteType sX] [QuasiCompact sX] [LocallyOfFiniteType sS] [QuasiCompact sS]
    [LocallyOfFiniteType (j ≫ sS)] [QuasiCompact (j ≫ sS)]
    (E : DerivedModules (ULift.{u + 1} (ZMod ℓ)) X₀)
    (A : DerivedModules (ULift.{u + 1} (ZMod ℓ)) W)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ Limits.pullback sX sS)
    (hA : HomologyStalkZero (ULift.{u + 1} (ZMod ℓ)) (z ≫ pullback.snd sX sS)
      ((pushforward _ j).obj A)) :
    HomologyStalkZero (ULift.{u + 1} (ZMod ℓ)) z
      ((pushforward _ (pullback.fst (pullback.snd sX sS) j)).obj
        (((tensor _ (Limits.pullback (pullback.snd sX sS) j)).obj
          ((pullback _ (pullback.fst (pullback.snd sX sS) j)).obj
            ((pullback _ (pullback.fst sX sS)).obj E))).obj
          ((pullback _ (pullback.snd (pullback.snd sX sS) j)).obj A))) := by
  haveI : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  have hn : IsUnit ((ℓ : ℕ) : K) := hℓ
  have hX' : IsPullback (pullback.fst sX sS) (pullback.snd sX sS) sX sS :=
    IsPullback.of_hasPullback sX sS
  have hY : IsPullback (pullback.fst (pullback.snd sX sS) j) (pullback.snd (pullback.snd sX sS) j)
      (pullback.snd sX sS) j := IsPullback.of_hasPullback _ j
  haveI : QuasiCompact j := Scheme.quasiCompact_of_finiteType K (j ≫ sS) sS j
  haveI : QuasiSeparated j := Scheme.quasiSeparated_of_finiteType K (j ≫ sS) j
  haveI := isIso_tensorBaseChangeMap_of_finiteType K ℓ hn sX sS (pullback.fst sX sS)
    (pullback.snd sX sS) (pullback.fst (pullback.snd sX sS) j)
    (pullback.snd (pullback.snd sX sS) j) j hX' hY E A
  have hK : HomologyStalkZero (ULift.{u + 1} (ZMod ℓ)) z
      ((pullback _ (pullback.snd sX sS)).obj ((pushforward _ j).obj A)) :=
    HomologyStalkZero.pullback _ _ _ hA
  have h1 := HomologyStalkZero.tensor z ((pullback _ (pullback.fst sX sS)).obj E) _ hK
  exact h1.of_iso (asIso (tensorBaseChangeMap (ULift.{u + 1} (ZMod ℓ)) (pullback.snd sX sS) j
    (pullback.fst (pullback.snd sX sS) j) (pullback.snd (pullback.snd sX sS) j) hY.w
    ((pullback _ (pullback.fst sX sS)).obj E) A))

/-- **Künneth vanishing for `R(id × j)_*`, sheaf form.** In the situation of
`homologyStalkZero_pushforward_tensor_of_open`, for sheaves of `Λ̲`-modules `N` on `X₀` and `A` on
`W` (`Λ = ℤ/ℓ`): if all the stalks `(R^p j_* A)_{z ≫ snd}` of the (abelian) higher direct images
vanish, then all the stalks at `z` of `R^q h_*` of the underlying abelian sheaf of
`p⁻¹N ⊗ e⁻¹A` vanish. Only the stalks of `R^p j_*A` are needed (not those of `N`). -/
theorem isZero_stalk_rightDerived_pushforward_sheafTensor_of_open (K : Type u) [Field K]
    (ℓ : ℕ) [Fact ℓ.Prime]
    (hℓ : IsUnit (ℓ : K)) {X₀ S W : Scheme.{u}} (sX : X₀ ⟶ Spec (.of K))
    (sS : S ⟶ Spec (.of K)) (j : W ⟶ S) [IsOpenImmersion j]
    [LocallyOfFiniteType sX] [QuasiCompact sX] [LocallyOfFiniteType sS] [QuasiCompact sS]
    [LocallyOfFiniteType (j ≫ sS)] [QuasiCompact (j ≫ sS)]
    (N : SheafOfModules.{u + 1} (Stacks.EtaleCohomology.ProjectionFormulaConstant.etaleRing
      (ULift.{u + 1} (ZMod ℓ)) X₀))
    (A : SheafOfModules.{u + 1} (Stacks.EtaleCohomology.ProjectionFormulaConstant.etaleRing
      (ULift.{u + 1} (ZMod ℓ)) W))
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ Limits.pullback sX sS)
    (hA : ∀ p : ℕ, IsZero ((smallEtaleStalkAb (z ≫ pullback.snd sX sS)).obj
      (((smallEtalePushforwardAb j).rightDerived p).obj
        ((etaleToSheaf (ULift.{u + 1} (ZMod ℓ)) W).obj A)))) (q : ℕ) :
    IsZero ((smallEtaleStalkAb z).obj
      (((smallEtalePushforwardAb (pullback.fst (pullback.snd sX sS) j)).rightDerived q).obj
        ((etaleToSheaf (ULift.{u + 1} (ZMod ℓ)) _).obj
          (((Stacks.SheafOfModules.Tensor.sheafTensor
            (ringedTopos (ULift.{u + 1} (ZMod ℓ)) (Limits.pullback (pullback.snd sX sS) j)).O).obj
            ((ringedToposHom (ULift.{u + 1} (ZMod ℓ))
              (pullback.fst (pullback.snd sX sS) j)).pullbackTopos.obj
              ((ringedToposHom (ULift.{u + 1} (ZMod ℓ))
                (pullback.fst sX sS)).pullbackTopos.obj N))).obj
            ((ringedToposHom (ULift.{u + 1} (ZMod ℓ))
              (pullback.snd (pullback.snd sX sS) j)).pullbackTopos.obj A))))) := by
  have hA' : HomologyStalkZero (ULift.{u + 1} (ZMod ℓ)) (z ≫ pullback.snd sX sS)
      ((pushforward _ j).obj ((DerivedCategory.singleFunctor _ 0).obj A)) :=
    (homologyStalkZero_pushforward_single_iff _ j _ A).2 hA
  have h := homologyStalkZero_pushforward_tensor_of_open K ℓ hℓ sX sS j
    ((DerivedCategory.singleFunctor _ 0).obj N) ((DerivedCategory.singleFunctor _ 0).obj A) z hA'
  obtain ⟨e⟩ := nonempty_tensor_single_iso ℓ (Limits.pullback (pullback.snd sX sS) j)
    ((ringedToposHom (ULift.{u + 1} (ZMod ℓ))
      (pullback.fst (pullback.snd sX sS) j)).pullbackTopos.obj
      ((ringedToposHom (ULift.{u + 1} (ZMod ℓ)) (pullback.fst sX sS)).pullbackTopos.obj N))
    ((ringedToposHom (ULift.{u + 1} (ZMod ℓ))
      (pullback.snd (pullback.snd sX sS) j)).pullbackTopos.obj A)
  have e1 := (pullbackObjSingleFunctorObjIsoOfExact (ULift.{u + 1} (ZMod ℓ))
    (pullback.fst sX sS) 0 N)
  have e2 := pullbackObjSingleFunctorObjIsoOfExact (ULift.{u + 1} (ZMod ℓ))
    (pullback.fst (pullback.snd sX sS) j) 0 ((ringedToposHom (ULift.{u + 1} (ZMod ℓ))
      (pullback.fst sX sS)).pullbackTopos.obj N)
  have e3 := pullbackObjSingleFunctorObjIsoOfExact (ULift.{u + 1} (ZMod ℓ))
    (pullback.snd (pullback.snd sX sS) j) 0 A
  have a1 := ((tensor (ULift.{u + 1} (ZMod ℓ)) (Limits.pullback (pullback.snd sX sS) j)).mapIso
    (((pullback (ULift.{u + 1} (ZMod ℓ)) (pullback.fst (pullback.snd sX sS) j)).mapIso e1) ≪≫
      e2)).app
    ((pullback (ULift.{u + 1} (ZMod ℓ)) (pullback.snd (pullback.snd sX sS) j)).obj
      ((DerivedCategory.singleFunctor _ 0).obj A))
  have a2 := ((tensor (ULift.{u + 1} (ZMod ℓ)) (Limits.pullback (pullback.snd sX sS) j)).obj
    ((DerivedCategory.singleFunctor _ 0).obj
      ((ringedToposHom (ULift.{u + 1} (ZMod ℓ))
        (pullback.fst (pullback.snd sX sS) j)).pullbackTopos.obj
        ((ringedToposHom (ULift.{u + 1} (ZMod ℓ)) (pullback.fst sX sS)).pullbackTopos.obj
          N)))).mapIso e3
  have h2 := h.of_iso ((pushforward _ (pullback.fst (pullback.snd sX sS) j)).mapIso
    (a1 ≪≫ a2 ≪≫ e))
  exact (homologyStalkZero_pushforward_single_iff _ _ _ _).1 h2 q

/-- **Abelian-sheaf form of the Künneth vanishing.** An abelian sheaf `A` on `W_étale` killed by `ℓ`
is the underlying abelian sheaf of a sheaf of `ℤ/ℓ`-modules `A'` (`mem_essImage_etaleToSheaf_iff`);
if the stalks of all `R^p j_* A` at `z ≫ snd` vanish, then for every sheaf of `ℤ/ℓ`-modules `N`
on `X₀` the stalks at `z` of `R^q h_*` of `p⁻¹N ⊗ e⁻¹A'` vanish. -/
theorem exists_isZero_stalk_rightDerived_pushforward_sheafTensor_of_open (K : Type u) [Field K]
    (ℓ : ℕ) [Fact ℓ.Prime]
    (hℓ : IsUnit (ℓ : K)) {X₀ S W : Scheme.{u}} (sX : X₀ ⟶ Spec (.of K))
    (sS : S ⟶ Spec (.of K)) (j : W ⟶ S) [IsOpenImmersion j]
    [LocallyOfFiniteType sX] [QuasiCompact sX] [LocallyOfFiniteType sS] [QuasiCompact sS]
    [LocallyOfFiniteType (j ≫ sS)] [QuasiCompact (j ≫ sS)]
    (A : Sheaf W.smallEtaleTopology AddCommGrpCat.{u + 1}) (hA0 : ℓ • 𝟙 A = 0)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ Limits.pullback sX sS)
    (hA : ∀ p : ℕ, IsZero ((smallEtaleStalkAb (z ≫ pullback.snd sX sS)).obj
      (((smallEtalePushforwardAb j).rightDerived p).obj A))) :
    ∃ A' : SheafOfModules.{u + 1} (Stacks.EtaleCohomology.ProjectionFormulaConstant.etaleRing
        (ULift.{u + 1} (ZMod ℓ)) W),
      Nonempty ((etaleToSheaf (ULift.{u + 1} (ZMod ℓ)) W).obj A' ≅ A) ∧
      ∀ (N : SheafOfModules.{u + 1} (Stacks.EtaleCohomology.ProjectionFormulaConstant.etaleRing
          (ULift.{u + 1} (ZMod ℓ)) X₀)) (q : ℕ),
      IsZero ((smallEtaleStalkAb z).obj
      (((smallEtalePushforwardAb (pullback.fst (pullback.snd sX sS) j)).rightDerived q).obj
        ((etaleToSheaf (ULift.{u + 1} (ZMod ℓ)) _).obj
          (((Stacks.SheafOfModules.Tensor.sheafTensor
            (ringedTopos (ULift.{u + 1} (ZMod ℓ)) (Limits.pullback (pullback.snd sX sS) j)).O).obj
            ((ringedToposHom (ULift.{u + 1} (ZMod ℓ))
              (pullback.fst (pullback.snd sX sS) j)).pullbackTopos.obj
              ((ringedToposHom (ULift.{u + 1} (ZMod ℓ))
                (pullback.fst sX sS)).pullbackTopos.obj N))).obj
            ((ringedToposHom (ULift.{u + 1} (ZMod ℓ))
              (pullback.snd (pullback.snd sX sS) j)).pullbackTopos.obj A'))))) := by
  obtain ⟨A', ⟨e⟩⟩ := (mem_essImage_etaleToSheaf_iff ℓ W A).2 hA0
  refine ⟨A', ⟨e⟩, fun N q => ?_⟩
  refine isZero_stalk_rightDerived_pushforward_sheafTensor_of_open K ℓ hℓ sX sS j N A' z
    (fun p => (hA p).of_iso ?_) q
  exact ((smallEtaleStalkAb (z ≫ pullback.snd sX sS)).mapIso
    (((smallEtalePushforwardAb j).rightDerived p).mapIso e))

end Stacks.EtaleCohomology.EtaleCoefficients
