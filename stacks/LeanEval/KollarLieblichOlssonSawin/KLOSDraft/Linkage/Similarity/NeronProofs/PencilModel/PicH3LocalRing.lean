module

public import Mathlib
public import StacksFrontier.RingTheory.UniqueFactorizationDomain.HeightOneOrders

set_option maxSynthPendingDepth 3

/-!
# Ring-theoretic part of the local factorisation
-/

@[expose] public noncomputable section

open Stacks.RingTheory.HeightOneOrders

namespace KLOS.Lsim

section
variable {R K : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
  [Field K] [Algebra R K] [IsFractionRing R K]

/-- The order at a height-one prime of the image of a generator of a nonzero prime. -/
theorem ordFrac_gen_eq {π : R} (hπ0 : π ≠ 0) (hπ : (Ideal.span {π}).IsPrime)
    (q : PrimeSpectrum R) (hq : q.asIdeal.height = 1) :
    letI : IsDiscreteValuationRing
        (Localization.subalgebra.ofField K _ q.asIdeal.primeCompl_le_nonZeroDivisors) :=
      isDiscreteValuationRing_of_height_eq_one q.asIdeal hq _
    Ring.ordFrac
        (Localization.subalgebra.ofField K _ q.asIdeal.primeCompl_le_nonZeroDivisors)
        (algebraMap R K π) =
      if Ideal.span {π} = q.asIdeal then WithZero.exp 1 else 1 := by
  classical
  let A := Localization.subalgebra.ofField K _ q.asIdeal.primeCompl_le_nonZeroDivisors
  have : IsDiscreteValuationRing A := isDiscreteValuationRing_of_height_eq_one q.asIdeal hq A
  have hcomp : algebraMap R K π = algebraMap A K (algebraMap R A π) := rfl
  rw [hcomp]
  split_ifs with heq
  · have hmax : IsLocalRing.maximalIdeal A = Ideal.span {algebraMap R A π} := by
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal q.asIdeal A, ← heq, Ideal.map_span,
        Set.image_singleton]
    exact Ring.ordFrac_irreducible
      (IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal _
        ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R A)).mpr hπ0) hmax)
  · have hu : IsUnit (algebraMap R A π) := by
      have htop : Ideal.map (algebraMap R A) (Ideal.span {π}) = ⊤ :=
        IsLocalization.AtPrime.map_eq_top_of_not_le (S := A) (p := q.asIdeal)
          fun hle => heq (Ideal.eq_of_le_of_height_le _ hle (by
            rw [hq]
            exact Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors
              (mem_nonZeroDivisors_of_ne_zero hπ0)))
      rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_eq_top] at htop
      exact htop
    exact Ring.ordFrac_of_isUnit hu

/-- The ordFrac of `π ^ (-n)` times the indicator. -/
theorem ordFrac_gen_zpow {π : R} (hπ0 : π ≠ 0) (hπ : (Ideal.span {π}).IsPrime)
    (q : PrimeSpectrum R) (hq : q.asIdeal.height = 1) (n : ℤ) :
    letI : IsDiscreteValuationRing
        (Localization.subalgebra.ofField K _ q.asIdeal.primeCompl_le_nonZeroDivisors) :=
      isDiscreteValuationRing_of_height_eq_one q.asIdeal hq _
    Ring.ordFrac
        (Localization.subalgebra.ofField K _ q.asIdeal.primeCompl_le_nonZeroDivisors)
        ((algebraMap R K π) ^ n) =
      if Ideal.span {π} = q.asIdeal then WithZero.exp n else 1 := by
  classical
  have := ordFrac_gen_eq (K := K) hπ0 hπ q hq
  simp only [map_zpow₀, this]
  split_ifs
  · rw [← WithZero.exp_zsmul]; simp
  · simp

/-- **Ring-theoretic local factorisation.** -/
theorem exists_unit_decomp_of_ordFrac {ι : Type*} (S : Finset ι) (π : ι → R) (n : ι → ℤ)
    (hπ0 : ∀ b ∈ S, π b ≠ 0) (hπ : ∀ b ∈ S, (Ideal.span {π b}).IsPrime)
    (f : K) (hf : f ≠ 0)
    (hord : ∀ (q : PrimeSpectrum R) (hq : q.asIdeal.height = 1),
      letI : IsDiscreteValuationRing
          (Localization.subalgebra.ofField K _ q.asIdeal.primeCompl_le_nonZeroDivisors) :=
        isDiscreteValuationRing_of_height_eq_one q.asIdeal hq _
      Ring.ordFrac
          (Localization.subalgebra.ofField K _ q.asIdeal.primeCompl_le_nonZeroDivisors) f =
        ∏ b ∈ S, if Ideal.span {π b} = q.asIdeal then WithZero.exp (n b) else 1) :
    ∃ u : Rˣ, f = algebraMap R K (u : R) * ∏ b ∈ S, (algebraMap R K (π b)) ^ n b := by
  classical
  have hπK : ∀ b ∈ S, algebraMap R K (π b) ≠ 0 := fun b hb =>
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr (hπ0 b hb)
  set P : K := ∏ b ∈ S, (algebraMap R K (π b)) ^ n b with hP
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun b hb => zpow_ne_zero _ (hπK b hb)
  set g : K := f / P with hg
  have hg0 : g ≠ 0 := div_ne_zero hf hP0
  have key : ∀ (q : PrimeSpectrum R) (hq : q.asIdeal.height = 1),
      letI : IsDiscreteValuationRing
          (Localization.subalgebra.ofField K _ q.asIdeal.primeCompl_le_nonZeroDivisors) :=
        isDiscreteValuationRing_of_height_eq_one q.asIdeal hq _
      Ring.ordFrac
          (Localization.subalgebra.ofField K _ q.asIdeal.primeCompl_le_nonZeroDivisors) g = 1 := by
    intro q hq
    letI : IsDiscreteValuationRing
          (Localization.subalgebra.ofField K _ q.asIdeal.primeCompl_le_nonZeroDivisors) :=
        isDiscreteValuationRing_of_height_eq_one q.asIdeal hq _
    have hPo : Ring.ordFrac
          (Localization.subalgebra.ofField K _ q.asIdeal.primeCompl_le_nonZeroDivisors) P =
        ∏ b ∈ S, if Ideal.span {π b} = q.asIdeal then WithZero.exp (n b) else 1 := by
      rw [hP, map_prod]
      exact Finset.prod_congr rfl fun b hb => ordFrac_gen_zpow (hπ0 b hb) (hπ b hb) q hq (n b)
    rw [hg, map_div₀, hord q hq, hPo, div_self]
    exact Finset.prod_ne_zero_iff.mpr fun b _ => by split_ifs <;> simp
  have hmem : ∀ z : K, z ≠ 0 → (∀ (q : PrimeSpectrum R) (hq : q.asIdeal.height = 1),
      letI : IsDiscreteValuationRing
          (Localization.subalgebra.ofField K _ q.asIdeal.primeCompl_le_nonZeroDivisors) :=
        isDiscreteValuationRing_of_height_eq_one q.asIdeal hq _
      Ring.ordFrac
          (Localization.subalgebra.ofField K _ q.asIdeal.primeCompl_le_nonZeroDivisors) z = 1) →
      ∃ r : R, algebraMap R K r = z := by
    intro z _ hz
    have := mem_of_mem_heightOneLocalizations (R := R) (K := K) (z := z) fun q hq => by
      letI : IsDiscreteValuationRing
          (Localization.subalgebra.ofField K _ q.asIdeal.primeCompl_le_nonZeroDivisors) :=
        isDiscreteValuationRing_of_height_eq_one q.asIdeal hq _
      obtain ⟨a, ha, -⟩ := exists_generator_of_ordFrac_eq_one z (hz q hq)
      rw [← ha]
      exact a.2
    exact Algebra.mem_bot.mp this
  obtain ⟨r, hr⟩ := hmem g hg0 key
  obtain ⟨r', hr'⟩ := hmem g⁻¹ (inv_ne_zero hg0) fun q hq => by
    letI : IsDiscreteValuationRing
          (Localization.subalgebra.ofField K _ q.asIdeal.primeCompl_le_nonZeroDivisors) :=
        isDiscreteValuationRing_of_height_eq_one q.asIdeal hq _
    rw [map_inv₀]
    have := key q hq
    rw [this]; simp
  have hrr : r * r' = 1 := by
    apply IsFractionRing.injective R K
    rw [map_mul, hr, hr', map_one, mul_inv_cancel₀ hg0]
  have hrr' : r' * r = 1 := by rw [mul_comm]; exact hrr
  refine ⟨⟨r, r', hrr, hrr'⟩, ?_⟩
  simp only [hr, hg]
  rw [div_mul_cancel₀ _ hP0]

end

end KLOS.Lsim

end
