module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.ArithDefs

set_option maxSynthPendingDepth 3

/-!
# Helpers for `K1b`/`K1c`: the local ring `R_p` at a height-one prime is a DVR, and a square root
of a uniformizer (times a unit) is never étale over it.
-/

@[expose] public noncomputable section

namespace KLOS.MordellWeil.Weak.Kummer

open IsLocalRing

variable {K : Type*} [Field K] (R : Subalgebra ℤ K)

/-- The localisation of a model at a height-one prime is a discrete valuation ring. -/
theorem isDVR_localRing [IsModel R] (p : Ideal R) [p.IsPrime] (hp : p.height = 1) :
    IsDiscreteValuationRing (localRing R p) := by
  haveI : IsLocalization.AtPrime (localRing R p) p :=
    Localization.subalgebra.isLocalization_ofField K p.primeCompl _
  haveI : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℤ R
  haveI : IsNoetherianRing (localRing R p) :=
    IsLocalization.isNoetherianRing p.primeCompl _ inferInstance
  haveI : IsLocalRing (localRing R p) := IsLocalization.AtPrime.isLocalRing _ p
  haveI : IsIntegrallyClosed (localRing R p) :=
    isIntegrallyClosed_of_isLocalization (localRing R p) p.primeCompl
      (Ideal.primeCompl_le_nonZeroDivisors p)
  have hdim : ringKrullDim (localRing R p) = 1 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height p (localRing R p), hp]; rfl
  haveI : Ring.KrullDimLE 1 (localRing R p) := Ring.krullDimLE_iff.2 hdim.le
  have hp0 : p ≠ ⊥ := by
    rintro rfl
    simp at hp
  have hnf := IsLocalization.AtPrime.not_isField R hp0 (localRing R p)
  haveI : Ring.DimensionLEOne (localRing R p) :=
    ⟨fun hI hP => Ring.krullDimLE_one_iff_of_noZeroDivisors.1 inferInstance _ hI hP⟩
  haveI : IsDedekindDomain (localRing R p) :=
    (isDedekindDomain_iff (localRing R p) K).2
      ⟨inferInstance, inferInstance, inferInstance, fun {x} hx =>
        IsIntegrallyClosed.isIntegral_iff.1 hx⟩
  exact ((IsDiscreteValuationRing.TFAE (localRing R p) hnf).out 1 3).mpr ‹IsDedekindDomain _›

/-- Every nonzero element of the fraction field of a DVR is a power of a uniformizer times a unit. -/
theorem exists_zpow_mul_unit {A K : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field K] [Algebra A K] [IsFractionRing A K] {π : A} (hπ : Irreducible π) (x : K) (hx : x ≠ 0) :
    ∃ (n : ℤ) (u : Aˣ), x = (algebraMap A K π) ^ n * algebraMap A K (u : A) := by
  obtain ⟨a, c, hc, rfl⟩ := IsFractionRing.div_surjective (A := A) x
  have hc0 : c ≠ 0 := nonZeroDivisors.ne_zero hc
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at hx
  obtain ⟨m, u1, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha0 hπ
  obtain ⟨k, u2, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hc0 hπ
  have hπ0 : algebraMap A K π ≠ 0 := by
    simpa using hπ.ne_zero
  refine ⟨(m : ℤ) - k, u1 * u2⁻¹, ?_⟩
  have hu2 : algebraMap A K (u2 : A) ≠ 0 := by simpa using u2.ne_zero
  rw [zpow_sub₀ hπ0, zpow_natCast, zpow_natCast]
  simp only [Units.val_mul, map_mul, map_pow]
  have : algebraMap A K ((u2⁻¹ : Aˣ) : A) = (algebraMap A K (u2 : A))⁻¹ := by
    exact eq_inv_of_mul_eq_one_left (by rw [← map_mul]; simp)
  rw [this]
  field_simp

/-- A square root of (uniformizer × unit) is never étale over `A`. -/
theorem false_of_etale_sqrt_uniformizer {A K F : Type*} [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Field K] [Algebra A K] [IsFractionRing A K] [Field F]
    [Algebra A F] [Algebra K F] [IsScalarTower A K F] {π : A} (hπ : Irreducible π) (u : Aˣ)
    (y : F) (hy : y ^ 2 = algebraMap A F π * algebraMap A F (u : A))
    [Algebra.Etale A (integralClosure A F)] : False := by
  have hAF : Function.Injective (algebraMap A F) := by
    rw [IsScalarTower.algebraMap_eq A K F]
    exact (algebraMap K F).injective.comp (IsFractionRing.injective A K)
  have hπ0 : algebraMap A F π ≠ 0 := (map_ne_zero_iff _ hAF).2 hπ.ne_zero
  have hint : IsIntegral A y := by
    refine IsIntegral.of_pow two_pos ?_
    rw [hy, ← map_mul]
    exact isIntegral_algebraMap
  let yS : integralClosure A F := ⟨y, hint⟩
  have hrad := Algebra.FormallyUnramified.isRadical_map_isMaximal A (integralClosure A F)
    (maximalIdeal A)
  have hm : maximalIdeal A = Ideal.span {π} := (IsDiscreteValuationRing.irreducible_iff_uniformizer π).1 hπ
  have hyS2 : yS ^ 2 ∈ Ideal.map (algebraMap A (integralClosure A F)) (maximalIdeal A) := by
    have : yS ^ 2 = algebraMap A (integralClosure A F) (π * u) := by
      apply Subtype.ext
      simpa using hy
    rw [this]
    refine Ideal.mem_map_of_mem _ ?_
    rw [hm]
    exact Ideal.mem_span_singleton.2 (dvd_mul_right _ _)
  have hyS := hrad ⟨2, hyS2⟩
  rw [hm, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at hyS
  obtain ⟨s, hs⟩ := hyS
  have hs' : y = algebraMap A F π * (s : F) := by
    have := congrArg (fun z : integralClosure A F => (z : F)) hs
    simpa using this
  -- `π s² = u`
  have h1 : algebraMap A F π * (s : F) ^ 2 = algebraMap A F (u : A) := by
    have : algebraMap A F π * (algebraMap A F π * (s : F) ^ 2) =
        algebraMap A F π * algebraMap A F (u : A) := by
      rw [← hy, hs']; ring
    exact mul_left_cancel₀ hπ0 this
  -- so `u / π` is integral over `A`, hence in `A`
  set c : K := algebraMap A K (u : A) / algebraMap A K π with hc
  have hπK : algebraMap A K π ≠ 0 := by simpa using hπ.ne_zero
  have hcF : algebraMap K F c = (s : F) ^ 2 := by
    rw [hc, map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
      div_eq_iff hπ0, ← h1]
    ring
  have hcint : IsIntegral A c := by
    have h : IsIntegral A (algebraMap K F c) := by rw [hcF]; exact s.2.pow 2
    exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom A K F) (algebraMap K F).injective).1 h
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.1 hcint
  have hru : r * π = (u : A) := by
    apply IsFractionRing.injective A K
    rw [map_mul, hr, hc]
    field_simp
  exact hπ.not_isUnit (isUnit_of_mul_isUnit_right (hru ▸ u.isUnit))

end KLOS.MordellWeil.Weak.Kummer

end
