module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Proofs.FibreField
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Proofs.FractionFields
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Proofs.HilbertFinEtale
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Defs

set_option maxSynthPendingDepth 3

/-!
# Hilbert-set form of `hilbert_finite_etale` (node D4)

Same proof as `Neron.Spec.Proofs.hilbert_finite_etale_aux`, but retaining the Hilbert set
`{a | g(a) ≠ 0 ∧ P(a, X) irreducible}` instead of only its infiniteness (no Hilbertian hypothesis
is needed to *state* that the good set contains a Hilbert set).
-/

@[expose] public noncomputable section

open Polynomial KLOS.Neron.Spec KLOS.Neron.Spec.Proofs

universe u

namespace KLOS.Descent

variable {k : Type u} [Field k]

theorem exists_hilbert_poly_set {k : Type*} [Field k]
    {L : Type*} [Field L] [Algebra (RatFunc k) L] (θ : L)
    (hint : IsIntegral (RatFunc k) θ) (hsep : (minpoly (RatFunc k) θ).Separable) :
    ∃ P : (Polynomial k)[X], Irreducible P ∧ 0 < P.natDegree ∧
      (P.map (algebraMap (Polynomial k) (RatFunc k))).Separable ∧
      Polynomial.aeval θ (P.map (algebraMap (Polynomial k) (RatFunc k))) = 0 := by
  set m := minpoly (RatFunc k) θ with hm
  have hm0 : m ≠ 0 := minpoly.ne_zero hint
  obtain ⟨P, hprim, u, hu, hPm⟩ :=
    KLOS.exists_primitive_scalar_multiple (R := Polynomial k) (F := RatFunc k) m hm0
  have hmirr : Irreducible m := minpoly.irreducible hint
  have hirrmap : Irreducible (P.map (algebraMap (Polynomial k) (RatFunc k))) := by
    rw [hPm]
    exact (irreducible_isUnit_mul (Polynomial.isUnit_C.mpr (Ne.isUnit hu))).mpr hmirr
  have hPirr : Irreducible P :=
    (hprim.irreducible_iff_irreducible_map_fraction_map (K := RatFunc k)).mpr hirrmap
  have hdeg : P.natDegree = m.natDegree := by
    rw [← Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective (Polynomial k)
      (RatFunc k)) P, hPm, Polynomial.natDegree_C_mul hu]
  have hpos : 0 < P.natDegree := hdeg ▸ minpoly.natDegree_pos hint
  have hsepP : (P.map (algebraMap (Polynomial k) (RatFunc k))).Separable := by
    rw [hPm]
    have hunit : IsUnit (C u) := Polynomial.isUnit_C.mpr (Ne.isUnit hu)
    unfold Polynomial.Separable at hsep ⊢
    rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add]
    exact (isCoprime_mul_unit_left_left hunit _ _).mpr
      ((isCoprime_mul_unit_left_right hunit _ _).mpr hsep)
  refine ⟨P, hPirr, hpos, hsepP, ?_⟩
  have : Polynomial.aeval θ (C u * m) = 0 := by simp [hm, minpoly.aeval]
  rw [← hPm] at this
  exact this

theorem hilbert_finite_etale_set (f : k[X]) (hf : f ≠ 0)
    (B : Type u) [CommRing B] [IsDomain B] [Algebra (Localization.Away f) B]
    [Module.Finite (Localization.Away f) B] [Algebra.Etale (Localization.Away f) B] :
    KLOS.Descent.IsHilbertSet {a : k | ∃ h : f.eval a ≠ 0,
      KLOS.Neron.Spec.FibreIsField (A := Localization.Away f)
      (B := B) (evalAway f a h).toRingHom} := by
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
  obtain ⟨P, hPirr, hPpos, hPsep, hP0⟩ := exists_hilbert_poly_set (algebraMap B (FractionRing B) θ) hθint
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
  refine ⟨1, fun _ => P, f * d₀, mul_ne_zero hf hd₀ne, fun _ => ⟨hPirr, hPpos, hPsep⟩, ?_⟩
  rintro a ⟨ha, hPa⟩
  have hPa := hPa 0
  simp only [Polynomial.eval_mul, ne_eq, mul_eq_zero, not_or] at ha
  obtain ⟨hfa, hda⟩ := ha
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
  exact map_ker_isMaximal φ θ d hφd hd Q hQθ (hQφ ▸ hPa)

end KLOS.Descent

end
