module

public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.Localization.Away.AdjoinRoot
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology

set_option maxSynthPendingDepth 3

/-!
# Krull dimension of a localization `A_g` of a finite type domain of dimension `≤ 1`
-/

@[expose] public section

universe u

namespace KLOS.Descent

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A]

/-- For `A` a non-field finitely generated domain over an algebraically closed field `k` of
dimension `≤ 1` and `g ≠ 0`, `A_g` has Krull dimension exactly `1`.

(`≤`: primes of `A_g` are primes of `A`.  `≥`: `A_g` is not a field, since a field of finite type over
`k = k̄` equals `k` (Nullstellensatz), which would force `A = k` to be a field.) -/
theorem ringKrullDim_away_eq_one [IsAlgClosed k] [IsDomain A] [Algebra.FiniteType k A]
    [Ring.KrullDimLE 1 A] (hA : ¬ IsField A) (g : A) (hg : g ≠ 0) :
    ringKrullDim (Localization.Away g) = 1 := by
  haveI : IsDomain (Localization.Away g) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hg)
  have hinj : Function.Injective (algebraMap A (Localization.Away g)) :=
    IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors hg)
  apply le_antisymm
  · -- primes of `A_g` embed into primes of `A`
    have h : ringKrullDim (Localization.Away g) ≤ ringKrullDim A := by
      refine Order.krullDim_le_of_strictMono
        (PrimeSpectrum.comap (algebraMap A (Localization.Away g))) ?_
      intro p q hpq
      refine lt_of_le_of_ne (fun x hx => hpq.le hx) fun h => hpq.ne ?_
      exact PrimeSpectrum.localization_comap_injective (Localization.Away g)
        (Submonoid.powers g) h
    exact h.trans (by simpa using (Ring.krullDimLE_iff (n := 1)).1 inferInstance)
  · -- `A_g` is not a field
    have hnf : ¬ IsField (Localization.Away g) := by
      intro hF
      letI : Field (Localization.Away g) := hF.toField
      haveI := finite_of_finite_type_of_isJacobsonRing k (Localization.Away g)
      haveI : Algebra.IsIntegral k (Localization.Away g) := inferInstance
      have hsurj := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k)
        (K := Localization.Away g)).2
      have hA' : Function.Surjective (algebraMap k A) := by
        intro a
        obtain ⟨c, hc⟩ := hsurj (algebraMap A (Localization.Away g) a)
        refine ⟨c, hinj ?_⟩
        rw [← hc, ← IsScalarTower.algebraMap_apply]
      refine hA ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {a} ha => ?_⟩
      obtain ⟨c, rfl⟩ := hA' a
      have hc : c ≠ 0 := fun h => ha (by simp [h])
      exact ⟨algebraMap k A c⁻¹, by rw [← map_mul, mul_inv_cancel₀ hc, map_one]⟩
    obtain ⟨P, hP0, hP⟩ := Ring.not_isField_iff_exists_prime.1 hnf
    exact Order.one_le_krullDim_iff.2 ⟨⟨⊥, inferInstance⟩, ⟨P, hP⟩,
      lt_of_le_of_ne bot_le (fun h => hP0 (congrArg PrimeSpectrum.asIdeal h).symm)⟩

end KLOS.Descent
