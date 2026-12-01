module

public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.Localization.NumDen
public import Mathlib.RingTheory.SimpleRing.Principal

set_option maxSynthPendingDepth 3

/-!
# Weil's extension theorem: the commutative-algebra step

Let `O` be a Noetherian local unique factorization domain with fraction field `K`, `π : O → O'`
a surjection onto a domain (the restriction of local rings to a closed subscheme), and `g ∈ K` not
in `O`.  Then there is a prime `Q'` of `O'` of height `≤ 1` such that `g` is not in the
localisation of `O` at the prime `π⁻¹ Q'`.  (Krull's principal ideal theorem applied to the
denominator of `g`.)
-/

@[expose] public section

namespace KLOS.AV

open IsLocalRing

variable {O O' : Type*} [CommRing O] [IsDomain O] [UniqueFactorizationMonoid O]
  [IsNoetherianRing O] [IsLocalRing O] [CommRing O'] [IsDomain O'] [IsNoetherianRing O']
  {K : Type*} [Field K] [Algebra O K] [IsFractionRing O K]

theorem exists_prime_height_le_one_not_mem_localization (π : O →+* O')
    (hπ : Function.Surjective π) (g : K) (hg : ∀ x : O, algebraMap O K x ≠ g) :
    ∃ Q' : Ideal O', Q'.IsPrime ∧ Q'.height ≤ 1 ∧
      ¬ ∃ a s : O, s ∉ Q'.comap π ∧ algebraMap O K s * g = algebraMap O K a := by
  classical
  obtain ⟨a, b, hab, hg'⟩ := IsFractionRing.exists_reduced_fraction O g
  have hb0 : (b : O) ≠ 0 := nonZeroDivisors.coe_ne_zero b
  have hgb : algebraMap O K b * g = algebraMap O K a := by
    rw [← hg', mul_comm]; exact (IsLocalization.mk'_spec K a b)
  have hbunit : ¬ IsUnit (b : O) := by
    intro hu
    apply hg (a * ↑hu.unit⁻¹)
    have h1 : algebraMap O K (b : O) ≠ 0 := by simpa using hb0
    apply mul_left_cancel₀ h1
    rw [hgb, map_mul, ← mul_assoc, mul_comm (algebraMap O K (b : O)), mul_assoc, ← map_mul]
    simp [mul_comm, map_mul, ← mul_assoc]
  have hbm : (b : O) ∈ maximalIdeal O := (mem_maximalIdeal _).mpr hbunit
  have hJ : Ideal.span {π b} ≠ ⊤ := by
    intro htop
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (htop ▸ Submodule.mem_top : (1 : O') ∈ Ideal.span {π b})
    obtain ⟨d, rfl⟩ := hπ c
    have hker : (d * b - 1) ∈ RingHom.ker π := by
      rw [RingHom.mem_ker, map_sub, map_mul, map_one, hc, sub_self]
    have hkm : RingHom.ker π ≤ maximalIdeal O := by
      apply le_maximalIdeal
      rw [Ne, Ideal.eq_top_iff_one, RingHom.mem_ker, map_one]
      exact one_ne_zero
    have : (d * b - 1) ∈ maximalIdeal O := hkm hker
    have h2 : d * b ∈ maximalIdeal O := Ideal.mul_mem_left _ _ hbm
    have : (1 : O) ∈ maximalIdeal O := by
      have := Ideal.sub_mem _ h2 ‹(d * b - 1) ∈ maximalIdeal O›
      simpa using this
    exact (maximalIdeal.isMaximal O).ne_top ((Ideal.eq_top_iff_one _).mpr this)
  obtain ⟨m, hm, hJm⟩ := Ideal.exists_le_maximal _ hJ
  obtain ⟨Q', hQ'min, -⟩ := Ideal.exists_minimalPrimes_le hJm
  have hht : Q'.height ≤ 1 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ Q' hQ'min
  have hQ'prime : Q'.IsPrime := hQ'min.1.1
  refine ⟨Q', hQ'prime, hht, ?_⟩
  rintro ⟨a', s, hs, hsg⟩
  have hbQ : (b : O) ∈ Q'.comap π := Ideal.mem_comap.mpr (hQ'min.1.2 (Ideal.subset_span rfl))
  have key : s * a = a' * b := by
    apply IsFractionRing.injective O K
    rw [map_mul, map_mul, ← hgb, ← hsg]; ring
  have hbf := UniqueFactorizationMonoid.factors_prod hb0
  have hprodQ : (UniqueFactorizationMonoid.factors (b : O)).prod ∈ Q'.comap π := by
    obtain ⟨c, hc⟩ := hbf.symm.dvd
    rw [hc]; exact Ideal.mul_mem_right _ _ hbQ
  obtain ⟨p, hp, hpQ⟩ := (Ideal.IsPrime.multiset_prod_mem_iff_exists_mem inferInstance _).mp hprodQ
  have hpp : Prime p := UniqueFactorizationMonoid.prime_of_factor p hp
  have hpb : p ∣ (b : O) := UniqueFactorizationMonoid.dvd_of_mem_factors hp
  have hpsa : p ∣ s * a := key ▸ Dvd.dvd.mul_left hpb a'
  rcases hpp.dvd_or_dvd hpsa with hps | hpa
  · obtain ⟨c, hc⟩ := hps
    exact hs (by rw [hc]; exact Ideal.mul_mem_right _ _ hpQ)
  · exact hpp.not_unit (hab hpa hpb)

end KLOS.AV

end
