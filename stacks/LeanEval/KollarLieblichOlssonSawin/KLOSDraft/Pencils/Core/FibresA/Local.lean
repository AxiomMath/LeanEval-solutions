module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.FibresA.Trdeg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.FibresA.Dedekind
public import Mathlib.RingTheory.Adjoin.Polynomial.Transcendental

set_option maxSynthPendingDepth 3

/-!
# Local integrally closed subrings of a field of transcendence degree one are valuation rings
-/

@[expose] public noncomputable section

open Polynomial

namespace KLOS.Pencils

/-- Abstract form: `A` Dedekind, `L` a finite separable extension of `Frac A`, `E ⊇ L`, `R ⊆ E`
local and integrally closed in `E`, containing `A`; if some nonzero element of `A` is a nonunit of
`R`, then `R ∩ L` is a valuation ring of `L`. -/
theorem valuationRing_aux {A K0 L E : Type*} [CommRing A] [IsDomain A] [IsDedekindDomain A]
    [Field K0] [Field L] [Field E] [Algebra A K0] [IsFractionRing A K0] [Algebra K0 L]
    [Algebra A L] [IsScalarTower A K0 L] [FiniteDimensional K0 L] [Algebra.IsSeparable K0 L]
    [Algebra A E] [Algebra L E] [IsScalarTower A L E]
    (R : Subring E) [IsLocalRing R] (hint : ∀ z : E, IsIntegral R z → z ∈ R)
    (hA : ∀ x : A, algebraMap A E x ∈ R)
    (hintA : ∀ w : E, IsIntegral A w → IsIntegral R w)
    (a : A) (ha : a ≠ 0) (hnu : ¬ IsUnit (⟨algebraMap A E a, hA a⟩ : R))
    (hinj : Function.Injective (algebraMap A E)) (y : L) :
    algebraMap L E y ∈ R ∨ (algebraMap L E y)⁻¹ ∈ R := by
  haveI : IsDedekindDomain (integralClosure A L) := integralClosure.isDedekindDomain A K0 L
  haveI : IsFractionRing (integralClosure A L) L :=
    integralClosure.isFractionRing_of_finite_extension K0 L
  let RL : Subring L := R.comap (algebraMap L E)
  haveI : IsLocalRing RL := isLocalRing_comap (algebraMap L E) R
  have hC : ∀ c : integralClosure A L, algebraMap (integralClosure A L) L c ∈ RL := by
    intro c
    show algebraMap L E (algebraMap (integralClosure A L) L c) ∈ R
    apply hint
    have hc : IsIntegral A (algebraMap (integralClosure A L) L c) :=
      c.2
    exact hintA _ (IsIntegral.map (IsScalarTower.toAlgHom A L E) hc)
  let c0 : integralClosure A L := algebraMap A (integralClosure A L) a
  have hc0img : algebraMap L E (algebraMap (integralClosure A L) L c0) = algebraMap A E a := by
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  have hc0 : c0 ≠ 0 := fun h => ha (hinj (by
    rw [← hc0img, h]; simp))
  have hnu' : ¬ IsUnit (⟨algebraMap (integralClosure A L) L c0, hC c0⟩ : RL) := by
    intro hu
    apply hnu
    have := (isUnit_mk_iff RL _ (hC c0)).1 hu
    refine (isUnit_mk_iff R _ (hA a)).2 ⟨?_, ?_⟩
    · intro h0
      apply ha; apply hinj; simpa using h0
    · have h2 : algebraMap L E ((algebraMap (integralClosure A L) L c0)⁻¹) ∈ R := this.2
      rwa [map_inv₀, hc0img] at h2
  rcases valuationRing_of_dedekind RL hC c0 hc0 hnu' y with h | h
  · exact Or.inl h
  · right
    have h2 : algebraMap L E y⁻¹ ∈ R := h
    rwa [map_inv₀] at h2

variable {k E : Type*} [Field k] [Field E] [Algebra k E]

theorem valuationRing_of_nonunit [CharZero k] (hE : Algebra.trdeg k E = 1) (R : Subring E)
    [IsLocalRing R] (hk : ∀ c : k, algebraMap k E c ∈ R) (hint : ∀ z : E, IsIntegral R z → z ∈ R)
    {a : E} (haR : a ∈ R) (ha : Transcendental k a) (hnu : ¬ IsUnit (⟨a, haR⟩ : R)) (z : E) :
    z ∈ R ∨ z⁻¹ ∈ R := by
  set A := Algebra.adjoin k {a} with hA
  haveI : IsPrincipalIdealRing A :=
    IsPrincipalIdealRing.of_surjective (Polynomial.algEquivOfTranscendental k a ha : k[X] →+* A)
      (AlgEquiv.surjective _)
  haveI : IsDedekindDomain A := inferInstance
  haveI : FaithfulSMul A E := ⟨fun {x y} h => Subtype.ext (by simpa using h 1)⟩
  let K0 := FractionRing A
  letI : Algebra K0 E := FractionRing.liftAlgebra A E
  haveI : IsScalarTower A K0 E := FractionRing.isScalarTower_liftAlgebra A E
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  haveI : CharZero K0 := (algebraMap K0 E).charZero
  have hz : IsAlgebraic K0 z :=
    (IsFractionRing.isAlgebraic_iff A K0 E).1 (isAlgebraic_adjoin_of_trdeg_eq_one hE ha z)
  let L := IntermediateField.adjoin K0 {z}
  haveI : FiniteDimensional K0 L := IntermediateField.adjoin.finiteDimensional hz.isIntegral
  haveI : Algebra.IsSeparable K0 L := inferInstance
  have hzL : z ∈ L := IntermediateField.mem_adjoin_simple_self K0 z
  letI : Algebra L E := L.toAlgebra
  -- explicit `A`-algebra structure on `L` (through `K0`): the instance search for it is slow
  letI : Algebra A L := ((algebraMap K0 L).comp (algebraMap A K0)).toAlgebra
  haveI : @IsScalarTower A K0 L Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq fun x => rfl
  haveI : @IsScalarTower A L E Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq fun x => by
      rw [IsScalarTower.algebraMap_apply A K0 E x]; rfl
  let aA : A := ⟨a, Algebra.self_mem_adjoin_singleton k a⟩
  have ha0 : a ≠ 0 := fun h0 => ha (h0 ▸ isAlgebraic_zero)
  have := valuationRing_aux (A := A) (K0 := K0) (L := L) (E := E) R hint
    (fun x => adjoin_le_subring hk haR x x.2)
    (fun w h => isIntegral_subring_of_adjoin hk haR h) aA
    (fun h => ha0 (congrArg Subtype.val h)) hnu Subtype.val_injective ⟨z, hzL⟩
  have e : algebraMap L E ⟨z, hzL⟩ = z := rfl
  rwa [e] at this

end KLOS.Pencils

end
