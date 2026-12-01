module

public import StacksFrontier.AlgebraicGeometry.AmpleBridge.BaseChange
public import StacksFrontier.AlgebraicGeometry.RelativeAmpleAffineBase.Basic
public import StacksFrontier.AlgebraicGeometry.FibreDimensionBaseChange.Product
public import StacksFrontier.RingTheory.Smooth.RegularRing
public import StacksFrontier.RingTheory.RegularRing.Defs
public import StacksFrontier.RingTheory.RegularLocalRing.FlatLocalHom
public import Mathlib.RingTheory.Smooth.Field
public import Mathlib.RingTheory.Smooth.Locus
public import Mathlib.RingTheory.EssentialFiniteness
public import Mathlib.RingTheory.Localization.BaseChange
public import StacksFrontier.AlgebraicGeometry.Morphisms.CohenMacaulay.FibreStalk
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearEquivalence.Setup
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.DivisorGlue
public import StacksFrontier.RingTheory.GeometricallyNormal.TensorProduct
public import StacksFrontier.RingTheory.GeometricallyNormal.Separable
public import StacksFrontier.RingTheory.Flat.NormalFibres
public import StacksFrontier.FieldTheory.Separable.PerfectField
public import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Normal
public import StacksFrontier.AlgebraicGeometry.Variety.GeometricIrreducibleComponents.FunctionField
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.Projective
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearEquivalence.SetupLemmas.ProjCompare

set_option maxSynthPendingDepth 3

/-!
# Generic base-change helpers for the Ji pipeline over `K ⊇ k` (independent of `KernelExt`)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

universe u

namespace KLOS.Ji.BC

/-- Ampleness is stable under base change along any morphism of affine-target schemes
(`X ×_S S'` with `S`, `S'` affine). -/
theorem isAmple_pullback_fst {X S S' : Scheme.{u}} [IsAffine S] [IsAffine S'] (f : X ⟶ S)
    (g : S' ⟶ S) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    [SheafOfModules.IsInvertible (pullback f g).presheaf (pullback f g).ringCatSheaf.2
      ((Scheme.Modules.pullback (pullback.fst f g)).obj L)]
    (hL : Scheme.Modules.IsAmple X L) :
    Scheme.Modules.IsAmple (pullback f g) ((Scheme.Modules.pullback (pullback.fst f g)).obj L) := by
  have h1 : Stacks.Ample.IsAmple X L := (Stacks.AmpleBridge.isAmple_iff_isAmple X L).mpr hL
  have h2 : Stacks.RelativeAmple.IsRelativelyAmple f L :=
    (Stacks.RelativeAmpleAffineBase.isRelativelyAmple_iff_isAmple f L).mpr h1
  have h3 := Stacks.AmpleBridge.relativelyAmpleBaseChange (IsPullback.of_hasPullback f g) L
    ((Stacks.AmpleBridge.isRelativelyAmple_iff_isRelativelyAmple f L).mp h2)
  have h4 : Stacks.Ample.IsAmple (pullback f g) ((Scheme.Modules.pullback (pullback.fst f g)).obj L) :=
    (Stacks.RelativeAmpleAffineBase.isRelativelyAmple_iff_isAmple (pullback.snd f g) _).mp
      ((Stacks.AmpleBridge.isRelativelyAmple_iff_isRelativelyAmple (pullback.snd f g) _).mpr h3)
  exact (Stacks.AmpleBridge.isAmple_iff_isAmple _ _).mp h4

/-- Dimension is invariant under base change along a field extension. -/
theorem topologicalKrullDim_baseChange_eq {k K : Type u} [Field k] [Field K] [Algebra k K]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] :
    topologicalKrullDim
        ↑(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) =
      topologicalKrullDim X :=
  AlgebraicGeometry.topologicalKrullDim_pullback_spec_algebraMap k K f

section Algebraic

open scoped TensorProduct

universe v w

/-- **Generic smoothness of a finitely generated field extension of a perfect field.**  A field
`κ` essentially of finite type over a perfect field `k` is the fraction field of a smooth
`k`-subalgebra. -/
theorem exists_smooth_subalgebra_isFractionRing (k : Type u) (κ : Type v) [Field k] [Field κ]
    [Algebra k κ] [PerfectField k] [Algebra.EssFiniteType k κ] :
    ∃ C : Subalgebra k κ, Algebra.Smooth k C ∧ IsFractionRing C κ := by
  obtain ⟨S₀, M, hft, hloc⟩ := (Algebra.essFiniteType_iff_exists_subalgebra k κ).mp ‹_›
  have hfr : IsFractionRing S₀ κ := by
    refine IsFractionRing.of_field _ _ fun z => ?_
    obtain ⟨⟨a, m⟩, h⟩ := IsLocalization.surj M z
    refine ⟨a, m, ?_⟩
    have hm : algebraMap S₀ κ m ≠ 0 := by
      exact (IsLocalization.map_units κ m).ne_zero
    rw [eq_div_iff hm]; exact h
  haveI : Algebra.FiniteType k S₀ := hft
  haveI : Algebra.FinitePresentation k S₀ := Algebra.FinitePresentation.of_finiteType.mp hft
  haveI : IsLocalization (⊥ : Ideal S₀).primeCompl κ := by
    simpa [Ideal.primeCompl_bot] using (inferInstance : IsLocalization (nonZeroDivisors S₀) κ)
  haveI : Algebra.FormallySmooth k κ := inferInstance
  have hsm : Algebra.IsSmoothAt k (⊥ : Ideal S₀) := by
    refine Algebra.FormallySmooth.of_equiv
      ((IsLocalization.algEquiv (⊥ : Ideal S₀).primeCompl (Localization.AtPrime (⊥ : Ideal S₀)) κ).symm.restrictScalars k)
  obtain ⟨f, hf, hfs⟩ := Algebra.IsSmoothAt.exists_notMem_smooth k (⊥ : Ideal S₀)
  have hf0 : f ≠ 0 := fun h => hf (by simp [h])
  have hunit : IsUnit ((S₀.val : S₀ →ₐ[k] κ) f) := by
    refine isUnit_iff_ne_zero.mpr ?_
    simpa using hf0
  let φ : Localization.Away f →ₐ[k] κ := IsLocalization.Away.liftAlgHom f hunit
  have hinjS : Function.Injective (algebraMap S₀ (Localization.Away f)) :=
    IsLocalization.injective (Localization.Away f) (powers_le_nonZeroDivisors_of_noZeroDivisors hf0)
  have hφ : Function.Injective φ := by
    refine (IsLocalization.lift_injective_iff (M := Submonoid.powers f) _).mpr ?_
    intro x y
    constructor
    · intro h
      exact congrArg Subtype.val (hinjS h)
    · intro h
      exact congrArg _ (Subtype.ext h)
  refine ⟨φ.range, Algebra.Smooth.of_equiv (AlgEquiv.ofInjective φ hφ), ?_⟩
  refine IsFractionRing.of_field _ _ fun z => ?_
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := S₀) z
  have hmem : ∀ s : S₀, (s : κ) ∈ φ.range := fun s =>
    ⟨algebraMap S₀ (Localization.Away f) s, by
      simp [φ, IsLocalization.Away.liftAlgHom_apply]⟩
  exact ⟨⟨_, hmem a⟩, ⟨_, hmem b⟩, rfl⟩

/-- **Field extensions are geometrically regular in characteristic `0`.**  If `κ/k` is a field
extension essentially of finite type over a perfect field `k` and `K/k` is any field extension,
then `K ⊗_k κ` is a regular ring. -/
theorem isRegularRing_tensor_field (k : Type u) (κ : Type v) (K : Type w) [Field k] [Field κ]
    [Field K] [Algebra k κ] [Algebra k K] [PerfectField k] [Algebra.EssFiniteType k κ] :
    IsRegularRing (K ⊗[k] κ) := by
  obtain ⟨C, hC, hfr⟩ := exists_smooth_subalgebra_isFractionRing k κ
  haveI : Algebra.Smooth k C := hC
  haveI : IsLocalization (nonZeroDivisors C) κ := hfr
  haveI : Algebra.Smooth K (K ⊗[k] C) := Algebra.Smooth.baseChange k C K
  haveI : IsRegularRing (K ⊗[k] C) := Algebra.isRegularRing_of_smooth K (K ⊗[k] C)
  let M' : Submonoid (K ⊗[k] C) :=
    (nonZeroDivisors C).map (Algebra.TensorProduct.includeRight (R := k) (A := K))
  haveI : IsRegularRing (Localization M') := isRegularRing_of_isLocalization M'
  let e : K ⊗[k] κ ≃ₐ[K] Localization M' :=
    IsLocalization.tensorProductEquivOfMapIncludeRight k K (nonZeroDivisors C) κ (Localization M')
  exact IsRegularRing.of_ringEquiv e.symm.toRingEquiv

end Algebraic

section Fibre

/-- **Regularity ascends along a flat morphism with regular fibre** (local form, Stacks 031E
read on stalks): if `g : X ⟶ Y` is flat, `X`, `Y` are locally noetherian, the local ring of `Y`
at `g x` is regular and the local ring of the fibre of `g` through `x` at `x` is regular, then
the local ring of `X` at `x` is regular. -/
theorem isRegularLocalRing_stalk_of_flat_of_fibre {X Y : Scheme.{u}} (g : X ⟶ Y) [Flat g]
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y] (x : X)
    (hY : IsRegularLocalRing (Y.presheaf.stalk (g x)))
    (hF : IsRegularLocalRing ((g.fiber (g x)).presheaf.stalk (g.asFiber x))) :
    IsRegularLocalRing (X.presheaf.stalk x) := by
  letI : Algebra (Y.presheaf.stalk (g x)) (X.presheaf.stalk x) := (g.stalkMap x).hom.toAlgebra
  haveI : IsLocalHom (algebraMap (Y.presheaf.stalk (g x)) (X.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (g.stalkMap x).hom)
  haveI : Module.Flat (Y.presheaf.stalk (g x)) (X.presheaf.stalk x) := Flat.stalkMap g x
  haveI : IsNoetherianRing (Y.presheaf.stalk (g x)) := inferInstance
  haveI : IsNoetherianRing (X.presheaf.stalk x) := inferInstance
  refine isRegularLocalRing_of_flat_of_closedFibre _ _ hY ?_ inferInstance
  exact IsRegularLocalRing.of_ringEquiv (AlgebraicGeometry.quotientStalkEquivFiberStalk g x).symm

/-- The residue-field map of a morphism locally of finite type is essentially of finite type. -/
theorem essFiniteType_residueFieldMap {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFiniteType f]
    (x : X) : (f.residueFieldMap x).hom.EssFiniteType :=
  (LocallyOfFiniteType.stalkMap f x).residueFieldMap

/-- For `f : X ⟶ Spec k` locally of finite type and `y : X`, the structure morphism
`Spec κ(y) ⟶ X ⟶ Spec k` is `Spec ψ` for a ring map `ψ : k → κ(y)` that is essentially of finite
type (`κ(y)` is a finitely generated field over `k`). -/
theorem exists_residueField_structure {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (y : X) :
    ∃ ψ : CommRingCat.of k ⟶ X.residueField y, ψ.hom.EssFiniteType ∧
      X.fromSpecResidueField y ≫ f = Spec.map ψ := by
  let pt : PrimeSpectrum k := f y
  let a : CommRingCat.of k ⟶ CommRingCat.of pt.asIdeal.ResidueField :=
    CommRingCat.ofHom (algebraMap k pt.asIdeal.ResidueField)
  let e := Scheme.Spec.residueFieldIso (.of k) pt
  refine ⟨a ≫ e.inv ≫ f.residueFieldMap y, ?_, ?_⟩
  · have h1 : a.hom.EssFiniteType := by
      have : Algebra.EssFiniteType k pt.asIdeal.ResidueField :=
        Algebra.essFiniteType_residueField_of_finiteType (R := k) (T := k) pt.asIdeal
      exact (RingHom.essFiniteType_algebraMap).mpr this
    have h2 : e.inv.hom.EssFiniteType :=
      (RingHom.FiniteType.of_surjective _ e.symm.commRingCatIsoToRingEquiv.surjective).essFiniteType
    exact (h1.comp h2).comp (essFiniteType_residueFieldMap f y)
  · rw [← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
      ← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField]
    simp only [Spec.map_comp, Category.assoc]
    rfl

/-- The stalk of a scheme of the form `Spec R` with `R` a regular ring is a regular local ring. -/
theorem isRegularLocalRing_stalk_spec (R : Type u) [CommRing R] [IsRegularRing R]
    (z : Spec (CommRingCat.of R)) : IsRegularLocalRing ((Spec (CommRingCat.of R)).presheaf.stalk z) :=
  by
  haveI : z.asIdeal.IsPrime := z.isPrime
  haveI : IsRegularLocalRing (Localization.AtPrime z.asIdeal) :=
    IsRegularRing.isRegularLocalRing_localization z.asIdeal
  exact IsRegularLocalRing.of_ringEquiv
    (Spec.stalkIso (CommRingCat.of R) z).symm.commRingCatIsoToRingEquiv

/-- **The fibre of the base change projection `X_K ⟶ X` is regular** (char `0`, `X` locally of
finite type over `k`): its stalks are regular local rings, being localizations of
`K ⊗_k κ(y)`. -/
theorem isRegularLocalRing_stalk_fiber_baseChange {k K : Type u} [Field k] [Field K] [Algebra k K]
    [PerfectField k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (y : X)
    (z : (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K)))).fiber y) :
    IsRegularLocalRing
      (((pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K)))).fiber y).presheaf.stalk z) := by
  obtain ⟨ψ, hψ, hcomp⟩ := exists_residueField_structure f y
  letI : Algebra k (X.residueField y) := ψ.hom.toAlgebra
  haveI : Algebra.EssFiniteType k (X.residueField y) := by
    rw [← RingHom.essFiniteType_algebraMap, RingHom.algebraMap_toAlgebra]
    exact hψ
  let h := Spec.map (CommRingCat.ofHom (algebraMap k K))
  have hP : IsPullback (pullback.fst (pullback.fst f h) (X.fromSpecResidueField y) ≫
        pullback.snd f h) (pullback.snd (pullback.fst f h) (X.fromSpecResidueField y)) h
        (X.fromSpecResidueField y ≫ f) :=
    IsPullback.paste_horiz (IsPullback.of_hasPullback (pullback.fst f h)
      (X.fromSpecResidueField y)) (IsPullback.of_hasPullback f h).flip
  have hP' : IsPullback (pullback.fst (pullback.fst f h) (X.fromSpecResidueField y) ≫
        pullback.snd f h) (pullback.snd (pullback.fst f h) (X.fromSpecResidueField y)) h
        (Spec.map (CommRingCat.ofHom (algebraMap k (X.residueField y)))) := by
    rw [hcomp] at hP
    exact hP
  let e : (pullback.fst f h).fiber y ≅ Spec (CommRingCat.of (K ⊗[k] X.residueField y)) :=
    hP'.isoPullback ≪≫ pullbackSpecIso k K (X.residueField y)
  haveI : IsRegularRing (K ⊗[k] X.residueField y) := isRegularRing_tensor_field k _ K
  haveI := isRegularLocalRing_stalk_spec (K ⊗[k] X.residueField y) (e.hom z)
  exact IsRegularLocalRing.of_ringEquiv (asIso (e.hom.stalkMap z)).commRingCatIsoToRingEquiv

/-- **Regularity ascends along a field extension in characteristic `0`.**  If `X` is locally of
finite type over a perfect field `k` and `K/k` is any field extension, then the stalk of `X_K` at
a point is a regular local ring as soon as the stalk of `X` at its image is. -/
theorem isRegularLocalRing_stalk_baseChange {k K : Type u} [Field k] [Field K] [Algebra k K]
    [PerfectField k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    (x : ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K)))))
    (hx : IsRegularLocalRing (X.presheaf.stalk (pullback.fst f
      (Spec.map (CommRingCat.ofHom (algebraMap k K))) x))) :
    IsRegularLocalRing
      ((pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K)))).presheaf.stalk x) := by
  haveI : Flat (Spec.map (CommRingCat.ofHom (algebraMap k K))) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    exact (RingHom.flat_algebraMap_iff).mpr inferInstance
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  haveI : IsLocallyNoetherian (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) :=
    inferInstance
  exact isRegularLocalRing_stalk_of_flat_of_fibre
    (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) x hx
    (isRegularLocalRing_stalk_fiber_baseChange f _ _)

end Fibre

section NPVarParts

open KLOS.LeanEvalDefs

/-- The base change of a projective morphism (in the LeanEval sense) is projective. -/
theorem isProjectiveHom_snd {X : Scheme.{u}} {R S : Type u} [CommRing R] [CommRing S]
    {f : X ⟶ Spec (.of R)} (hf : IsProjectiveHom f) (g : Spec (.of S) ⟶ Spec (.of R)) :
    IsProjectiveHom (pullback.snd f g) :=
  KLOS.isProjectiveHom_of_isProjectiveMorphism
    (AlgebraicGeometry.IsProjectiveMorphism.baseChange (KLOS.isProjectiveMorphism_of_isProjectiveHom hf) g)

/-- For an integral `k`-scheme in characteristic `0`, "`k` is algebraically closed in the function
field" (the `algClosed` field of `NPVar`) is equivalent to "the separable closure of `k` in the
residue field at the generic point is trivial" (the form used by Stacks 054Q). -/
theorem algClosed_iff_separableClosure_eq_bot {k : Type u} [Field k] [CharZero k]
    {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ Spec (.of k)) :
    (letI := functionFieldAlgebra f;
      ∀ a : X.functionField, IsAlgebraic k a → a ∈ Set.range (algebraMap k X.functionField)) ↔
    (letI : Algebra k (X.residueField (genericPoint X)) :=
        ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation (genericPoint X)).hom.toAlgebra;
      separableClosure k (X.residueField (genericPoint X)) = ⊥) := by
  letI := functionFieldAlgebra f
  letI : Algebra k (X.residueField (genericPoint X)) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation (genericPoint X)).hom.toAlgebra
  let φ : X.functionField →ₐ[k] X.residueField (genericPoint X) :=
    { (X.residue (genericPoint X)).hom with commutes' := fun c => rfl }
  have hinj : Function.Injective φ := RingHom.injective (X.residue (genericPoint X)).hom
  have hsurj : Function.Surjective φ := IsLocalRing.residue_surjective
  constructor
  · intro h
    refine bot_unique fun x hx => ?_
    obtain ⟨a, rfl⟩ := hsurj x
    have h1 : IsAlgebraic k (φ a) := (mem_separableClosure_iff.mp hx).isIntegral.isAlgebraic
    have h2 : IsAlgebraic k a := (isAlgebraic_algHom_iff φ hinj).mp h1
    obtain ⟨c, hc⟩ := h a h2
    exact Algebra.mem_bot.mpr ⟨c, by rw [← hc]; exact (φ.commutes c).symm⟩
  · intro h a ha
    have h1 : IsAlgebraic k (φ a) := (isAlgebraic_algHom_iff φ hinj).mpr ha
    have h2 : φ a ∈ separableClosure k (X.residueField (genericPoint X)) :=
      mem_separableClosure_iff.mpr (PerfectField.separable_of_irreducible
        (minpoly.irreducible (isAlgebraic_iff_isIntegral.mp h1)))
    rw [h] at h2
    obtain ⟨c, hc⟩ := Algebra.mem_bot.mp h2
    exact ⟨c, hinj (by rw [φ.commutes]; exact hc)⟩

/-- A normal projective variety (in the sense of `NPVar`) is geometrically irreducible over `k`:
`k` is (separably) algebraically closed in its function field (Stacks 054Q). -/
theorem geometricallyIrreducible_of_npvar {k : Type u} [Field k] {X : Scheme.{u}}
    {f : X ⟶ Spec (.of k)} (hX : NPVar X k f) : GeometricallyIrreducible f := by
  haveI := hX.charZero
  haveI := hX.irreducible
  haveI := hX.isIntegral
  have tf := geometricallyIrreducible_tfae_functionField k X f (genericPoint X)
    (genericPoint_spec X)
  exact (tf.out 3 1).mp ((algClosed_iff_separableClosure_eq_bot f).mp hX.algClosed)

/-- The base change `X_K` of a normal projective variety is irreducible. -/
theorem irreducibleSpace_baseChange_of_npvar {k K : Type u} [Field k] [Field K] [Algebra k K]
    {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} (hX : NPVar X k f) :
    IrreducibleSpace ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) := by
  haveI := geometricallyIrreducible_of_npvar hX
  exact GeometricallyIrreducible.geometrically_irreducibleSpace _ _ _ (.of_hasPullback _ _)

/-- If `X_K` is integral and geometrically irreducible over `K`, then `K` is algebraically closed
in the function field of `X_K` (characteristic `0`). -/
theorem algClosed_of_geometricallyIrreducible {K : Type u} [Field K] [CharZero K] {Y : Scheme.{u}}
    [IsIntegral Y] (g : Y ⟶ Spec (.of K)) [GeometricallyIrreducible g] :
    (letI := functionFieldAlgebra g;
      ∀ a : Y.functionField, IsAlgebraic K a → a ∈ Set.range (algebraMap K Y.functionField)) := by
  have tf := geometricallyIrreducible_tfae_functionField K Y g (genericPoint Y)
    (genericPoint_spec Y)
  exact (algClosed_iff_separableClosure_eq_bot g).mpr ((tf.out 1 3).mp ‹_›)

/-- `Spec A ×_k Spec K` is normal when `A` is a normal ring and `K/k` is a field extension of a
perfect field (Stacks 06DF: a geometrically normal algebra tensor a normal ring is normal). -/
theorem isNormal_pullback_of_isAffine {k K : Type u} [Field k] [Field K] [Algebra k K]
    [PerfectField k] {E : Scheme.{u}} [IsAffine E] [IsNormal E] (ψ : E ⟶ Spec (.of k)) :
    IsNormal (pullback ψ (Spec.map (CommRingCat.ofHom (algebraMap k K)))) := by
  have hA : IsNormalRing Γ(E, ⊤) := isNormalRing_appTop_of_isNormal E
  letI : Algebra k Γ(E, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ ψ.appTop).hom.toAlgebra
  have hψ : E.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (algebraMap k Γ(E, ⊤))) = ψ := by
    show E.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso (.of k)).inv ≫ ψ.appTop) = ψ
    rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
      toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  haveI : IsIso E.toSpecΓ := inferInstance
  have hP : IsPullback (pullback.fst ψ (Spec.map (CommRingCat.ofHom (algebraMap k K))) ≫
        E.toSpecΓ) (pullback.snd ψ (Spec.map (CommRingCat.ofHom (algebraMap k K))))
      (Spec.map (CommRingCat.ofHom (algebraMap k Γ(E, ⊤))))
      (Spec.map (CommRingCat.ofHom (algebraMap k K))) :=
    (IsPullback.of_hasPullback ψ (Spec.map (CommRingCat.ofHom (algebraMap k K)))).of_iso
      (Iso.refl _) (asIso E.toSpecΓ) (Iso.refl _) (Iso.refl _) (by simp) (by simp)
      (by simp [hψ]) (by simp)
  let e : pullback ψ (Spec.map (CommRingCat.ofHom (algebraMap k K))) ≅
      Spec (CommRingCat.of (Γ(E, ⊤) ⊗[k] K)) :=
    hP.isoPullback ≪≫ pullbackSpecIso k Γ(E, ⊤) K
  haveI : Algebra.IsSeparableExtension k K := Algebra.isSeparableExtension_of_perfectField k K
  haveI : Algebra.IsGeometricallyNormal k K := Algebra.IsGeometricallyNormal.of_isSeparableExtension
  have hring : IsNormalRing (Γ(E, ⊤) ⊗[k] K) :=
    IsNormalRing.congr (Algebra.TensorProduct.comm k K Γ(E, ⊤)).toRingEquiv
      (Algebra.IsGeometricallyNormal.isNormalRing_tensorProduct_of_isNormalRing k K Γ(E, ⊤) hA)
  haveI : IsNormal (Spec (CommRingCat.of (Γ(E, ⊤) ⊗[k] K))) :=
    isNormal_of_isNormalRing_appTop
      (IsNormalRing.congr (Scheme.ΓSpecIso (CommRingCat.of (Γ(E, ⊤) ⊗[k] K))).symm.commRingCatIsoToRingEquiv hring)
  exact isNormal_of_iso e

/-- **Normality is stable under base change along a field extension** (perfect base field). -/
theorem isNormal_baseChange {k K : Type u} [Field k] [Field K] [Algebra k K] [PerfectField k]
    {X : Scheme.{u}} [IsNormal X] (f : X ⟶ Spec (.of k)) :
    IsNormal (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) := by
  refine IsNormal.of_openCover (Scheme.Pullback.openCoverOfLeft X.affineCover f _) fun (i : X.affineCover.I₀) => ?_
  have : IsOpenImmersion (X.affineCover.f i) := X.affineCover.map_prop i
  haveI hnorm : IsNormal (X.affineCover.X i) := isNormal_of_iso (X.affineCover.f i).isoOpensRange
  exact isNormal_pullback_of_isAffine (X.affineCover.f i ≫ f)

/-- A normal irreducible scheme is integral. -/
theorem isIntegral_of_isNormalScheme_of_irreducibleSpace {Y : Scheme.{u}} [IrreducibleSpace Y]
    (hY : IsNormalScheme Y) : IsIntegral Y := by
  haveI : ∀ x : Y, IsDomain (Y.presheaf.stalk x) := fun x => (hY x).1
  haveI : IsReduced Y := isReduced_of_isReduced_stalk Y
  exact isIntegral_of_irreducibleSpace_of_isReduced Y

/-- **The base change of a normal projective variety to any field extension is a normal
projective variety** (characteristic `0`: `X` is geometrically irreducible, geometrically normal;
`K` is algebraically closed in the function field of `X_K` because `X_K` is geometrically
irreducible over `K`). -/
theorem npvar_baseChange_of_npvar {k K : Type u} [Field k] [Field K] [Algebra k K]
    {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} (hX : NPVar X k f) :
    NPVar (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) K
      (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) := by
  haveI := hX.charZero
  haveI : PerfectField k := PerfectField.ofCharZero
  haveI : IsNormal X := KLOS.isNormal_of_isNormalScheme hX.normal
  have hirr := irreducibleSpace_baseChange_of_npvar (K := K) hX
  have hnorm : IsNormalScheme (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) :=
    haveI := isNormal_baseChange (K := K) f
    KLOS.isNormalScheme_of_isNormal _
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  haveI := isIntegral_of_isNormalScheme_of_irreducibleSpace hnorm
  haveI := geometricallyIrreducible_of_npvar hX
  exact ⟨charZero_of_injective_algebraMap (algebraMap k K).injective, hirr, hnorm,
    isProjectiveHom_snd hX.proj _, algClosed_of_geometricallyIrreducible _⟩

end NPVarParts

end KLOS.Ji.BC

end
