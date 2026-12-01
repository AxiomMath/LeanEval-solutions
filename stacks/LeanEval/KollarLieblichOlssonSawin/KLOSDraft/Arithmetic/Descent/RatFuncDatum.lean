module

public import Mathlib.Algebra.Polynomial.Eval.Irreducible
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.CoreDatum
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.HilbertRatFunc.Bridge

set_option maxSynthPendingDepth 3

/-!
# Datum form of the bridge `K` ↦ `K(t)`: Hilbert sets of `K(t)` restricted to `K`
-/

@[expose] public noncomputable section

open Polynomial

namespace KLOS.Descent

open KLOS.HilbertRatFunc

open KLOS.HilbertRatFunc.Bridge in
theorem datum_ratFunc (K : Type*) [Field K] [CharZero K] (f : (Polynomial (RatFunc K))[X])
    (hf : Irreducible f) (hdeg : 0 < f.natDegree) :
    ∃ (p0 : (Polynomial K)[X]) (b : Polynomial K), b ≠ 0 ∧ Irreducible p0 ∧ 0 < p0.natDegree ∧
      (p0.map (algebraMap (Polynomial K) (RatFunc K))).Separable ∧
      ∀ c : K, b.eval c ≠ 0 → Irreducible (p0.map (Polynomial.evalRingHom c)) →
        Irreducible (f.map (Polynomial.evalRingHom (algebraMap K (RatFunc K) c))) := by
  obtain ⟨q, hq, f1, hf1⟩ := exists_clear K f
  have hqL : algebraMap K[X] (RatFunc K) q ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hq
  have hf0 : f ≠ 0 := hf.ne_zero
  have hf1ne : f1 ≠ 0 := by
    rintro rfl
    simp only [Polynomial.map_zero] at hf1
    exact mul_ne_zero (by simpa using hqL) hf0 hf1.symm
  have ha : f1.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf1ne
  have hgm : f1.integralNormalization.Monic := monic_integralNormalization hf1ne
  -- the generic fibre
  let E := RatFunc (RatFunc K)
  let β' := (algebraMap (RatFunc K)[X] E).comp (beta K)
  have hβ'inj : Function.Injective β' :=
    (IsFractionRing.injective (RatFunc K)[X] E).comp (beta_injective K)
  have hfE : Irreducible (f.map (algebraMap (RatFunc K)[X] E)) :=
    (hf.isPrimitive hdeg.ne').irreducible_iff_irreducible_map_fraction_map.mp hf
  have hf1E : Irreducible (f1.map β') := by
    rw [← Polynomial.map_map, hf1, Polynomial.map_mul, map_C]
    refine (irreducible_isUnit_mul (isUnit_C.mpr (IsUnit.mk0 _ ?_))).mpr hfE
    exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (by simpa using hqL)
  have hgE : Irreducible (f1.integralNormalization.map β') :=
    (irreducible_map_integralNormalization_iff f1 β'
      ((map_ne_zero_iff _ hβ'inj).mpr ha)).mpr hf1E
  -- the hom `K(T)[t] → E`
  have hinj : Function.Injective
      ((algebraMap (RatFunc K)[X] E).comp (mapRingHom (algebraMap K (RatFunc K)))) :=
    (IsFractionRing.injective (RatFunc K)[X] E).comp
      (Polynomial.map_injective _ (algebraMap K (RatFunc K)).injective)
  let φ : RatFunc K →+* E := IsFractionRing.lift hinj
  let χ : (RatFunc K)[X] →+* E :=
    eval₂RingHom φ (algebraMap (RatFunc K)[X] E (C RatFunc.X))
  have hsq : χ.comp (mapRingHom (algebraMap K[X] (RatFunc K))) = β' := by
    refine Polynomial.ringHom_ext' (Polynomial.ringHom_ext' ?_ ?_) ?_
    · ext x
      simp only [χ, φ, β', RingHom.comp_apply, coe_mapRingHom, Polynomial.map_C,
        coe_eval₂RingHom, eval₂_C, IsFractionRing.lift_algebraMap, beta_C_C]
    · simp only [χ, φ, β', RingHom.comp_apply, coe_mapRingHom, Polynomial.map_C,
        Polynomial.map_X, coe_eval₂RingHom, eval₂_C, IsFractionRing.lift_algebraMap, beta_C_X]
    · simp only [χ, φ, β', RingHom.comp_apply, coe_mapRingHom, Polynomial.map_X,
        coe_eval₂RingHom, eval₂_X, beta_X]
  have hirr : Irreducible (f1.integralNormalization.map
      (mapRingHom (algebraMap K[X] (RatFunc K)))) := by
    refine Monic.irreducible_of_irreducible_map χ _ (hgm.map _) ?_
    rw [Polynomial.map_map, hsq]
    exact hgE
  obtain ⟨p0, b0, hb0, hp0, hpd, hps, hmain⟩ := core_datum K _ hgm hirr
  obtain ⟨n, hn⟩ : ∃ n, (f1.leadingCoeff).coeff n ≠ 0 := by
    by_contra h; push Not at h; exact ha (Polynomial.ext (by simpa using h))
  refine ⟨p0, b0 * (f1.leadingCoeff).coeff n, mul_ne_zero hb0 hn, hp0, hpd, hps, fun c hc hc' => ?_⟩
  rw [Polynomial.eval_mul, mul_ne_zero_iff] at hc
  have hc2 : mapRingHom (evalRingHom c) f1.leadingCoeff ≠ 0 := by
    intro h
    apply hc.2
    have := congrArg (fun p => p.coeff n) h
    simpa [coeff_map] using this
  have hc := hmain c hc.1 hc'
  let ψ := (algebraMap K[X] (RatFunc K)).comp (mapRingHom (evalRingHom c))
  have hψa : ψ f1.leadingCoeff ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hc2
  have hgL : Irreducible (f1.integralNormalization.map ψ) := by
    rw [← Polynomial.map_map]
    exact ((hgm.map (mapRingHom (evalRingHom c))).irreducible_iff_irreducible_map_fraction_map).mp hc
  have hψ : ψ = (evalRingHom (algebraMap K (RatFunc K) c)).comp (beta K) :=
    (evalRingHom_comp_beta K c).symm
  have hf1c : Irreducible (f1.map ψ) :=
    (irreducible_map_integralNormalization_iff f1 ψ hψa).mp hgL
  rw [hψ, ← Polynomial.map_map, hf1, Polynomial.map_mul, map_C] at hf1c
  refine (irreducible_isUnit_mul (isUnit_C.mpr (IsUnit.mk0 _ ?_))).mp hf1c
  simpa using hqL

end KLOS.Descent

end
