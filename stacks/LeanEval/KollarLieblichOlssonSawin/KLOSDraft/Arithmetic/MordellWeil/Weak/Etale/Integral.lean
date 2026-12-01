module

public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Etale.Pi
public import Mathlib.RingTheory.Unramified.Dedekind
public import Mathlib.RingTheory.Unramified.Basic
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Smooth.Fiber
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

set_option maxSynthPendingDepth 3

/-!
# A finite unramified algebra over a Dedekind domain, mapped into a field

If `A` is a Dedekind domain with fraction field `K'`, `C` a finite formally unramified `A`-algebra
and `φ : C → Kb` an `A`-algebra map into a field extension of `K'`, then the integral closure of
`A` in `K'(φ C)` is `φ(C)`, which is a quotient of `C` (hence unramified), a domain finite over `A`
(hence Dedekind and torsion-free, so flat) and thus étale over `A` (when `C` is finite presented).
-/

@[expose] public noncomputable section

namespace KLOS.MordellWeil.Weak.Etale

open Algebra

variable {A K' Kb C : Type*} [CommRing A] [IsDomain A] [IsDedekindDomain A]
  [Field K'] [Algebra A K'] [IsFractionRing A K'] [Field Kb] [Algebra K' Kb] [Algebra A Kb]
  [IsScalarTower A K' Kb] [CommRing C] [Algebra A C] [Module.Finite A C]
  [FormallyUnramified A C]

/-- The image of `φ` is a finite formally unramified `A`-algebra, which is a Dedekind domain. -/
theorem range_isDedekind (φ : C →ₐ[A] Kb) : IsDedekindDomain φ.range := by
  haveI : Module.Finite A φ.range :=
    Module.Finite.of_surjective (φ.rangeRestrict.toLinearMap) φ.rangeRestrict_surjective
  haveI : FormallyUnramified A φ.range :=
    FormallyUnramified.of_surjective φ.rangeRestrict φ.rangeRestrict_surjective
  exact IsDedekindDomain.of_formallyUnramified A φ.range

/-- Elements of `K'(φ C)` integral over `A` lie in `φ C`. -/
theorem mem_range_of_isIntegral (φ : C →ₐ[A] Kb) {x : Kb}
    (hxF : x ∈ IntermediateField.adjoin K' (Set.range φ)) (hx : IsIntegral A x) :
    x ∈ φ.range := by
  haveI := range_isDedekind φ
  let B := φ.range
  haveI : IsIntegrallyClosed B := inferInstance
  let L := FractionRing B
  have hinj : Function.Injective (Algebra.ofId B Kb) := fun a b h => Subtype.ext h
  let ι : L →ₐ[B] Kb := IsFractionRing.liftAlgHom (A := B) (K := L) (L := Kb)
    (g := Algebra.ofId B Kb) hinj
  have hι : ∀ b : B, ι (algebraMap B L b) = (b : Kb) := fun b =>
    IsFractionRing.lift_algebraMap hinj b
  let T : IntermediateField K' Kb := Subfield.toIntermediateField (ι.toRingHom.fieldRange) (by
    intro k
    obtain ⟨a, c, -, rfl⟩ := IsFractionRing.div_surjective (A := A) k
    have h1 : algebraMap K' Kb (algebraMap A K' a / algebraMap A K' c) =
        (algebraMap A B a : Kb) / (algebraMap A B c : Kb) := by
      rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
      rfl
    rw [h1]
    refine div_mem ⟨algebraMap B L (algebraMap A B a), hι _⟩ ⟨algebraMap B L (algebraMap A B c), hι _⟩)
  have hle : IntermediateField.adjoin K' (Set.range φ) ≤ T := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨c, rfl⟩
    exact ⟨algebraMap B L (φ.rangeRestrict c), hι _⟩
  obtain ⟨y, hy⟩ := hle hxF
  have hint : IsIntegral B (ι y) := by
    have : ι y = x := hy
    rw [this]; exact hx.tower_top
  have hy' : IsIntegral B y := (isIntegral_algHom_iff ι ι.injective).1 hint
  obtain ⟨b, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hy'
  have hy2 : ι (algebraMap B L b) = x := hy
  rw [← hy2, hι]
  exact b.2

include K' in
/-- The image of `φ` is étale over `A`. -/
theorem range_etale (φ : C →ₐ[A] Kb) : Algebra.Etale A φ.range := by
  haveI := range_isDedekind φ
  haveI : Module.Finite A φ.range :=
    Module.Finite.of_surjective (φ.rangeRestrict.toLinearMap) φ.rangeRestrict_surjective
  haveI : FormallyUnramified A φ.range :=
    FormallyUnramified.of_surjective φ.rangeRestrict φ.rangeRestrict_surjective
  haveI : Algebra.FinitePresentation A φ.range := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  haveI : FaithfulSMul A Kb := (faithfulSMul_iff_algebraMap_injective A Kb).2 (by
    rw [IsScalarTower.algebraMap_eq A K' Kb]
    exact (algebraMap K' Kb).injective.comp (IsFractionRing.injective A K'))
  haveI : Module.IsTorsionFree A φ.range := inferInstance
  haveI : Module.Flat A φ.range := inferInstance
  exact Algebra.Etale.of_formallyUnramified_of_flat

/-- **Main result**: the integral closure of `A` in `K'(φ C)` is étale over `A`. -/
theorem etale_integralClosure (φ : C →ₐ[A] Kb) :
    Algebra.Etale A (integralClosure A (IntermediateField.adjoin K' (Set.range φ))) := by
  haveI := range_etale (K' := K') φ
  let F := IntermediateField.adjoin K' (Set.range φ)
  let f : integralClosure A F →ₐ[A] φ.range :=
    { toFun := fun x => ⟨x.1.1, mem_range_of_isIntegral φ x.1.2 (by
        have := x.2
        exact (isIntegral_algHom_iff (F.val.restrictScalars A) F.val.injective).2 this)⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      have h' : a.1.1 = b.1.1 := congrArg (fun z : φ.range => z.1) h
      exact Subtype.ext (Subtype.ext h')
    · rintro ⟨y, c, rfl⟩
      have hF : φ c ∈ F := IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩
      refine ⟨⟨⟨φ c, hF⟩, ?_⟩, rfl⟩
      exact (isIntegral_algHom_iff (F.val.restrictScalars A) F.val.injective).1
        ((Algebra.IsIntegral.isIntegral c).map φ)
  exact Algebra.Etale.of_equiv (AlgEquiv.ofBijective f hf).symm

end KLOS.MordellWeil.Weak.Etale

end
