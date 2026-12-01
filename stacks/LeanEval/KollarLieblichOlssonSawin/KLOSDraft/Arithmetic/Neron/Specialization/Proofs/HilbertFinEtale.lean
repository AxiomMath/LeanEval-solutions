module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Proofs.FibreField
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Proofs.FractionFields
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Proofs.HilbertPoly

set_option maxSynthPendingDepth 3

/-!
# Proof of `hilbert_finite_etale` (node HG)
-/

@[expose] public noncomputable section

open Polynomial

universe u

namespace KLOS.Neron.Spec.Proofs

variable {k : Type u} [Field k]

theorem evalAway_algebraMap (f : k[X]) (a : k) (h : f.eval a ≠ 0) (p : k[X]) :
    evalAway f a h (algebraMap k[X] (Localization.Away f) p) = p.eval a := by
  simp [evalAway, Polynomial.aeval_def]

theorem hilbert_finite_etale_aux (hH : KLOS.IsHilbertian k) (f : k[X]) (hf : f ≠ 0)
    (B : Type u) [CommRing B] [IsDomain B] [Algebra (Localization.Away f) B]
    [Module.Finite (Localization.Away f) B] [Algebra.Etale (Localization.Away f) B] :
    {a : k | ∃ h : f.eval a ≠ 0, KLOS.Neron.Spec.FibreIsField (A := Localization.Away f)
      (B := B) (evalAway f a h).toRingHom}.Infinite := by
  set A := Localization.Away f with hA
  haveI : IsDomain A :=
    IsLocalization.isDomain_localization (M := Submonoid.powers f)
      (powers_le_nonZeroDivisors_of_noZeroDivisors hf)
  haveI : Module.Flat A B := inferInstance
  have hinj : Function.Injective (algebraMap A B) := by
    have := Module.Flat.isTorsionFree (R := A) (M := B)
    exact Module.isTorsionFree_iff_algebraMap_injective.mp this
  haveI : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr hinj
  have hfK : IsUnit (algebraMap k[X] (RatFunc k) f) :=
    (map_ne_zero_iff _ (IsFractionRing.injective k[X] (RatFunc k))).mpr hf |>.isUnit
  letI : Algebra A (RatFunc k) :=
    (IsLocalization.Away.lift f (g := algebraMap k[X] (RatFunc k)) hfK).toAlgebra
  haveI : IsScalarTower k[X] A (RatFunc k) :=
    IsScalarTower.of_algebraMap_eq fun x => by
      simp [RingHom.algebraMap_toAlgebra, IsLocalization.Away.lift]
  haveI : IsFractionRing A (RatFunc k) :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (Submonoid.powers f) A (RatFunc k)
  -- the fraction field `L` of `B`
  have hLinj : Function.Injective ((algebraMap B (FractionRing B)).comp (algebraMap A B)) :=
    (IsFractionRing.injective B (FractionRing B)).comp hinj
  letI : Algebra (RatFunc k) (FractionRing B) :=
    (IsFractionRing.lift (A := A) (K := RatFunc k) hLinj).toAlgebra
  haveI : IsScalarTower A (RatFunc k) (FractionRing B) :=
    IsScalarTower.of_algebraMap_eq fun x => by
      rw [RingHom.algebraMap_toAlgebra, IsScalarTower.algebraMap_apply A B (FractionRing B)]
      exact (IsFractionRing.lift_algebraMap hLinj x).symm
  haveI : IsScalarTower A B (FractionRing B) := inferInstance
  haveI hfd : FiniteDimensional (RatFunc k) (FractionRing B) :=
    finiteDimensional_fractionRing (A := A) (K := RatFunc k) (B := B) (L := FractionRing B)
  haveI hsep : Algebra.IsSeparable (RatFunc k) (FractionRing B) :=
    isSeparable_fractionRing (A := A) (K := RatFunc k) (B := B) (L := FractionRing B)
  obtain ⟨θ, hθ⟩ := exists_generator (A := A) (K := RatFunc k) (B := B) (L := FractionRing B)
  obtain ⟨d, hd0, hd⟩ := exists_conductor (A := A) (K := RatFunc k) (L := FractionRing B) θ hθ
  have hθint : IsIntegral (RatFunc k) (algebraMap B (FractionRing B) θ) :=
    Algebra.IsIntegral.isIntegral _
  obtain ⟨P, hPinf, hP0⟩ := exists_hilbert_poly hH (algebraMap B (FractionRing B) θ) hθint
    (Algebra.IsSeparable.isSeparable _ _)
  set Q : A[X] := P.map (algebraMap k[X] A) with hQ
  have hQθ : Polynomial.aeval θ Q = 0 := by
    apply IsFractionRing.injective B (FractionRing B)
    rw [map_zero, ← Polynomial.aeval_algebraMap_apply (FractionRing B) θ Q,
      ← Polynomial.aeval_map_algebraMap (RatFunc k), hQ, Polynomial.map_map,
      ← IsScalarTower.algebraMap_eq]
    exact hP0
  -- bad points
  obtain ⟨⟨d₀, ⟨_, j, rfl⟩⟩, hd₀⟩ := IsLocalization.surj (Submonoid.powers f) d
  have hd₀ne : d₀ ≠ 0 := by
    rintro rfl
    simp only [map_zero] at hd₀
    have hu : IsUnit (algebraMap k[X] A (f ^ j)) :=
      IsLocalization.map_units A (⟨f ^ j, j, rfl⟩ : Submonoid.powers f)
    exact hd0 ((hu.mul_left_eq_zero).mp hd₀)
  have hbad : ({a : k | f.eval a = 0} ∪ {a : k | d₀.eval a = 0}).Finite :=
    (Polynomial.finite_setOf_isRoot hf).union (Polynomial.finite_setOf_isRoot hd₀ne)
  refine (hPinf.diff hbad).mono ?_
  rintro a ⟨ha, hab⟩
  simp only [Set.mem_union, Set.mem_setOf_eq, not_or] at hab ha
  obtain ⟨hfa, hda⟩ := hab
  refine ⟨hfa, ?_⟩
  set φ := evalAway f a hfa with hφ
  have hφd : φ d ≠ 0 := by
    intro h0
    have := congrArg φ hd₀
    rw [map_mul, h0, zero_mul, evalAway_algebraMap f a hfa] at this
    exact hda this.symm
  have hQφ : Q.map φ.toRingHom = P.map (Polynomial.evalRingHom a) := by
    rw [hQ, Polynomial.map_map]
    have : φ.toRingHom.comp (algebraMap k[X] A) = Polynomial.evalRingHom a :=
      RingHom.ext fun p => by simpa using evalAway_algebraMap f a hfa p
    rw [this]
  exact map_ker_isMaximal φ θ d hφd hd Q hQθ (hQφ ▸ ha)

end KLOS.Neron.Spec.Proofs

end
