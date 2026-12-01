module

public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import StacksFrontier.RingTheory.KrullAkizuki
public import Mathlib.RingTheory.KrullDimension.Field

set_option maxSynthPendingDepth 3

/-! Helper for C1b: Krull–Akizuki gives a DVR dominating a one-dimensional local domain. -/

@[expose] public noncomputable section

namespace KLOS.Abh.DVR

variable {K : Type*} [Field K]


theorem dimLEOne_of_dim_one (D : Type*) [CommRing D] [IsDomain D] (hdim : ringKrullDim D = 1) :
    Ring.DimensionLEOne D := by
  haveI : Ring.KrullDimLE 1 D := by
    rw [Ring.krullDimLE_iff]; exact hdim.le
  refine ⟨fun {p} hp hpp => ?_⟩
  exact (Ring.krullDimLE_one_iff_of_isPrime_bot.1 inferInstance) p hp hpp

theorem maximalIdeal_ne_bot_of_dim_one (D : Type*) [CommRing D] [IsDomain D] [IsLocalRing D]
    (hdim : ringKrullDim D = 1) : IsLocalRing.maximalIdeal D ≠ ⊥ := by
  intro h
  have hf : IsField D := IsLocalRing.isField_iff_maximalIdeal_eq.2 h
  have := ringKrullDim_eq_zero_of_isField hf
  rw [hdim] at this
  exact absurd this (by norm_num)

theorem exists_dvr (D : Type*) [CommRing D] [IsDomain D] [IsLocalRing D] [IsNoetherianRing D]
    (hdim : ringKrullDim D = 1) [Algebra D K] [IsFractionRing D K] :
    ∃ W : ValuationSubring K, IsDiscreteValuationRing W ∧
      (algebraMap D K).range ≤ W.toSubring ∧
      ∀ x ∈ IsLocalRing.maximalIdeal D, algebraMap D K x ∈ W.nonunits := by
  classical
  have hle : Ring.DimensionLEOne D := dimLEOne_of_dim_one D hdim
  let A : Subalgebra D K := integralClosure D K
  have hA : (algebraMap D K).range ≤ A.toSubring := by
    rintro _ ⟨d, rfl⟩
    exact isIntegral_algebraMap
  have hN : IsNoetherianRing A.toSubring := krull_akizuki D K K hdim A.toSubring hA
  have : IsNoetherianRing A := hN
  have : IsFractionRing A K := Localization.subalgebra.instIsFractionRingSubtypeMemSubalgebra K A
  have : IsIntegrallyClosed A := by
    refine (isIntegrallyClosed_iff K).2 fun {x} hx => ?_
    have hx' : IsIntegral D x := isIntegral_trans (R := D) x hx
    exact ⟨⟨x, hx'⟩, rfl⟩
  have : Ring.DimensionLEOne A := inferInstance
  have : IsDedekindDomain A := {}
  obtain ⟨M, hM, hMD⟩ : ∃ M : Ideal A, M.IsMaximal ∧
      M.comap (algebraMap D A) = IsLocalRing.maximalIdeal D := by
    haveI : Algebra.IsIntegral D A := inferInstance
    apply Ideal.exists_ideal_over_maximal_of_isIntegral (IsLocalRing.maximalIdeal D)
    intro x hx
    have hinj : Function.Injective (algebraMap D A) := fun a b h =>
      IsFractionRing.injective D K (congrArg Subtype.val h)
    have : x = 0 := hinj (by simpa using hx)
    simp [this]
  have hMbot : M ≠ ⊥ := by
    rintro rfl
    apply maximalIdeal_ne_bot_of_dim_one D hdim
    rw [← hMD]
    exact Ideal.comap_bot_of_injective _ (fun a b h =>
      IsFractionRing.injective D K (congrArg Subtype.val h))
  haveI := hM.isPrime
  let Am := Localization.AtPrime M
  haveI : IsDiscreteValuationRing Am :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A hMbot Am
  have hu : ∀ y : M.primeCompl, IsUnit (algebraMap A K y) := fun y => by
    refine IsUnit.mk0 _ ?_
    intro h0
    have : (y : A) = 0 := Subtype.ext (by simpa using h0)
    exact y.2 (this ▸ M.zero_mem)
  let φ : Am →+* K := IsLocalization.lift hu
  have hφ : ∀ a : A, φ (algebraMap A Am a) = algebraMap A K a := fun a => IsLocalization.lift_eq hu a
  have hφinj : Function.Injective φ := by
    refine (IsLocalization.lift_injective_iff (M := M.primeCompl) (S := Am) hu).2 fun x y => ?_
    constructor
    · intro h
      rw [IsLocalization.injective Am (M.primeCompl_le_nonZeroDivisors) h]
    · intro h
      have : x = y := Subtype.ext h
      rw [this]
  have hDA : ∀ d : D, algebraMap D K d = φ (algebraMap A Am (algebraMap D A d)) := fun d => by
    rw [hφ]; rfl
  have hR : ∀ x : K, x ∈ φ.range ∨ x⁻¹ ∈ φ.range := by
    intro x
    obtain ⟨d, e, he, rfl⟩ := IsFractionRing.div_surjective (A := D) x
    set a' : Am := algebraMap A Am (algebraMap D A d)
    set b' : Am := algebraMap A Am (algebraMap D A e)
    have hka : φ a' = algebraMap D K d := (hDA d).symm
    have hkb : φ b' = algebraMap D K e := (hDA e).symm
    have hb : algebraMap D K e ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective D K)).2 (nonZeroDivisors.ne_zero he)
    obtain ⟨c, hc | hc⟩ := ValuationRing.cond a' b'
    · right
      refine ⟨c, ?_⟩
      have h1 : algebraMap D K d * φ c = algebraMap D K e := by
        rw [← hka, ← map_mul, hc, hkb]
      have ha : algebraMap D K d ≠ 0 := by
        intro h0; rw [h0, zero_mul] at h1; exact hb h1.symm
      rw [inv_div]
      field_simp
      linear_combination h1
    · left
      refine ⟨c, ?_⟩
      have h1 : algebraMap D K e * φ c = algebraMap D K d := by
        rw [← hkb, ← map_mul, hc, hka]
      field_simp
      linear_combination h1
  let W : ValuationSubring K := ValuationSubring.ofSubring φ.range hR
  have hWeq : W.toSubring = φ.range := rfl
  let e : Am ≃+* W := RingEquiv.ofBijective φ.rangeRestrict
    ⟨fun a b h => hφinj (congrArg Subtype.val h), φ.rangeRestrict_surjective⟩
  have he : ∀ a, ((e a : W) : K) = φ a := fun a => rfl
  refine ⟨W, ?_, ?_, ?_⟩
  · exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e
  · rintro _ ⟨d, rfl⟩
    exact ⟨_, (hDA d).symm⟩
  · intro x hx
    rw [ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal]
    have hmem : algebraMap D K x ∈ W.toSubring := ⟨_, (hDA x).symm⟩
    refine ⟨hmem, ?_⟩
    have hx' : (⟨algebraMap D K x, hmem⟩ : W) = e (algebraMap A Am (algebraMap D A x)) :=
      Subtype.ext (by rw [he]; exact hDA x)
    rw [hx', IsLocalRing.mem_maximalIdeal, map_mem_nonunits_iff e,
      ← IsLocalRing.mem_maximalIdeal, IsLocalization.AtPrime.to_map_mem_maximal_iff Am M]
    rw [← Ideal.mem_comap, hMD]; exact hx

end KLOS.Abh.DVR
end
