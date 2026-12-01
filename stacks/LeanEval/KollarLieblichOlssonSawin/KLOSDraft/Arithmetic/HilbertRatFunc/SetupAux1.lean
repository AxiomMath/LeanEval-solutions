module

public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal

set_option maxSynthPendingDepth 3

/-!
# Auxiliary algebra for `exists_setup`

General lemmas: an integral primitive element, clearing denominators of elements of `N = F[ζ]`
into `A[ζ]`, and nonvanishing of specializations of nonzero algebraic elements.
-/

@[expose] public noncomputable section

open Polynomial IntermediateField

namespace KLOS.HilbertRatFunc

section Field

variable {A F N : Type*} [CommRing A] [IsDomain A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field N] [Algebra F N] [Algebra A N] [IsScalarTower A F N]

/-- A finite separable extension of the fraction field of `A` has a primitive element integral
over `A`. -/
theorem exists_integral_generator (A F N : Type*) [CommRing A] [IsDomain A] [Field F] [Algebra A F]
    [IsFractionRing A F] [Field N] [Algebra F N] [Algebra A N] [IsScalarTower A F N]
    [FiniteDimensional F N] [Algebra.IsSeparable F N] :
    ∃ ζ : N, IsIntegral A ζ ∧ Algebra.adjoin F {ζ} = ⊤ := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element F N
  have halg : IsAlgebraic A α :=
    (IsFractionRing.isAlgebraic_iff A F N).2 (Algebra.IsAlgebraic.isAlgebraic α)
  obtain ⟨y, hy, hint⟩ := halg.exists_integral_multiple
  refine ⟨y • α, hint, ?_⟩
  have hy' : algebraMap A F y ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A F)).2 hy
  have e : y • α = algebraMap A F y • α := (IsScalarTower.algebraMap_smul F y α).symm
  have htop : F⟮y • α⟯ = ⊤ := by
    rw [eq_top_iff, ← hα, IntermediateField.adjoin_simple_le_iff]
    have h1 : α = (algebraMap A F y)⁻¹ • (y • α) := by
      rw [e, smul_smul, inv_mul_cancel₀ hy', one_smul]
    have h2 : (algebraMap A F y)⁻¹ • (y • α) ∈ F⟮y • α⟯ :=
      IntermediateField.smul_mem _ (IntermediateField.mem_adjoin_simple_self F (y • α))
    rwa [← h1] at h2
  rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
    (Algebra.IsAlgebraic.isAlgebraic _), htop, IntermediateField.top_toSubalgebra]

theorem exists_mul_mem_adjoin {ζ : N} (hζ : Algebra.adjoin F {ζ} = ⊤) (γ : N) :
    ∃ s : A, s ≠ 0 ∧ algebraMap A N s * γ ∈ Algebra.adjoin A {ζ} := by
  have hγ : γ ∈ Algebra.adjoin F {ζ} := hζ ▸ Algebra.mem_top
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hγ
  obtain ⟨q, rfl⟩ := hγ
  obtain ⟨b, hb, hbq⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors A) q
  refine ⟨b, nonZeroDivisors.ne_zero hb, ?_⟩
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  refine ⟨IsLocalization.integerNormalization (nonZeroDivisors A) q, ?_⟩
  change aeval ζ _ = algebraMap A N b * aeval ζ q
  rw [← Polynomial.aeval_map_algebraMap F, hbq, ← IsScalarTower.algebraMap_smul F b q,
    smul_eq_C_mul, map_mul, aeval_C, IsScalarTower.algebraMap_apply A F N]

theorem exists_mul_mem_adjoin_finset {ζ : N} (hζ : Algebra.adjoin F {ζ} = ⊤) (T : Finset N) :
    ∃ s : A, s ≠ 0 ∧ ∀ γ ∈ T, algebraMap A N s * γ ∈ Algebra.adjoin A {ζ} := by
  classical
  choose f hf0 hf using exists_mul_mem_adjoin (A := A) hζ
  refine ⟨∏ γ ∈ T, f γ, Finset.prod_ne_zero_iff.2 fun γ _ => hf0 γ, fun γ hγ => ?_⟩
  rw [← Finset.prod_erase_mul _ _ hγ, map_mul, mul_assoc]
  exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (hf γ)

end Field

section Nonvanishing

variable {A R : Type*} [CommRing A] [CommRing R] [IsDomain R] [Algebra A R]

theorem exists_aeval_eq_zero_coeff_zero_ne_zero {r : R} (hr : r ≠ 0) (halg : IsAlgebraic A r) :
    ∃ q : A[X], q.coeff 0 ≠ 0 ∧ aeval r q = 0 := by
  obtain ⟨p, hp0, hp⟩ := halg
  obtain ⟨q, hpq, hndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp0 0
  refine ⟨q, ?_, ?_⟩
  · intro h
    exact hndvd (by simpa [X_dvd_iff] using h)
  · rw [hpq, map_mul, map_pow] at hp
    simpa [hr] using hp

theorem map_ne_zero_of_aeval_eq_zero {L : Type*} [CommRing L] {r : R} {q : A[X]}
    (hq : aeval r q = 0) (ψ : R →+* L) (hψ : ψ (algebraMap A R (q.coeff 0)) ≠ 0) : ψ r ≠ 0 := by
  intro h
  apply hψ
  have := congrArg ψ hq
  rw [aeval_def, hom_eval₂, h, eval₂_at_zero, map_zero ψ] at this
  simpa using this

end Nonvanishing

end KLOS.HilbertRatFunc

end
