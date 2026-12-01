module

public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.Localization.Finiteness

set_option maxSynthPendingDepth 3

/-!
# Good primitive elements

Part of leaf 1 of the splitting argument. Over a field of characteristic zero, a finite
separable extension `M` of `K = Frac A` has a primitive element that is integral over `A` and
transcendental over `k`; moreover for a finite extension of domains a primitive element of
`Frac B / Frac A` can be chosen in `B`.

## Main results
* `KLOS.Split.L1.exists_good_primitive` : primitive element of `M / K`, integral over `A`, transcendental
  over `k`.
* `KLOS.Split.L1.exists_primitive_in_B` : for `B` finite over `A` in characteristic zero, there is
  `θ ∈ B` generating `Frac B` over `Frac A`.
-/

@[expose] public noncomputable section

open Classical

universe u

namespace KLOS.Split.L1

lemma adjoin_smul_eq {K M : Type*} [Field K] [Field M] [Algebra K M] (x : M) (c : K)
    (hc : c ≠ 0) : IntermediateField.adjoin K {c • x} = IntermediateField.adjoin K {x} := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_simple_le_iff, Algebra.smul_def]
    exact mul_mem (IntermediateField.algebraMap_mem _ _) (IntermediateField.mem_adjoin_simple_self _ _)
  · rw [IntermediateField.adjoin_simple_le_iff]
    have h : algebraMap K M c⁻¹ * (c • x) = x := by
      rw [Algebra.smul_def, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
    have h2 := mul_mem (IntermediateField.algebraMap_mem (IntermediateField.adjoin K {c • x}) c⁻¹)
      (IntermediateField.mem_adjoin_simple_self K (c • x))
    rwa [h] at h2

lemma adjoin_add_eq {K M : Type*} [Field K] [Field M] [Algebra K M] (x : M) (c : K) :
    IntermediateField.adjoin K {x + algebraMap K M c} = IntermediateField.adjoin K {x} := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_simple_le_iff]
    exact add_mem (IntermediateField.mem_adjoin_simple_self _ _) (IntermediateField.algebraMap_mem _ _)
  · rw [IntermediateField.adjoin_simple_le_iff]
    have h : (x + algebraMap K M c) - algebraMap K M c = x := by ring
    have h2 := sub_mem (IntermediateField.mem_adjoin_simple_self K (x + algebraMap K M c))
      (IntermediateField.algebraMap_mem (IntermediateField.adjoin K {x + algebraMap K M c}) c)
    rwa [h] at h2

/-- Primitive element, integral over `A` and transcendental over `k`. -/
theorem exists_good_primitive {k A K M : Type*} [Field k] [CharZero k] [CommRing A] [IsDomain A]
    [Algebra k A] [Field K] [Algebra A K] [IsFractionRing A K] [Field M] [Algebra K M]
    [Algebra A M] [IsScalarTower A K M] [Algebra k M] [IsScalarTower k A M]
    [FiniteDimensional K M] [Algebra.IsSeparable K M] (e : A) (he : Transcendental k e) :
    ∃ ϑ : M, IsIntegral A ϑ ∧ IntermediateField.adjoin K {ϑ} = ⊤ ∧ Transcendental k ϑ := by
  obtain ⟨ϑ0, hϑ0⟩ := Field.exists_primitive_element K M
  have halg : IsAlgebraic A ϑ0 :=
    (IsFractionRing.isAlgebraic_iff A K M).2 (Algebra.IsAlgebraic.isAlgebraic ϑ0)
  obtain ⟨d, hd0, hd⟩ := halg.exists_integral_multiple
  have hdK : algebraMap A K d ≠ 0 := by
    simpa using (IsFractionRing.injective A K).ne hd0
  have hinj : Function.Injective (algebraMap A M) := by
    rw [IsScalarTower.algebraMap_eq A K M]
    exact (algebraMap K M).injective.comp (IsFractionRing.injective A K)
  set X : M := d • ϑ0 with hX
  have hXK : X = algebraMap A K d • ϑ0 := by
    rw [hX, algebraMap_smul]
  have hXtop : IntermediateField.adjoin K {X} = ⊤ := by
    rw [hXK, adjoin_smul_eq _ _ hdK]; exact hϑ0
  set e' : M := algebraMap A M e with he'
  have he'K : e' = algebraMap K M (algebraMap A K e) := by
    rw [he', IsScalarTower.algebraMap_apply A K M]
  have he'tr : Transcendental k e' := by
    intro h
    exact he ((isAlgebraic_algebraMap_iff (R := k) hinj).1 h)
  by_cases hX' : Transcendental k X
  · exact ⟨X, hd, hXtop, hX'⟩
  · refine ⟨X + e', hd.add (isIntegral_algebraMap), ?_, ?_⟩
    · rw [he'K, adjoin_add_eq]; exact hXtop
    · intro h
      have hXa : IsAlgebraic k X := not_not.1 hX'
      have : IsAlgebraic k (X + e' - X) := h.sub hXa
      rw [add_sub_cancel_left] at this
      exact he'tr this

/-- `B` finite over `A` (domains): a primitive element of `Frac B / Frac A` can be taken in `B`. -/
theorem exists_primitive_in_B {A B K L : Type*} [CommRing A] [IsDomain A] [CommRing B]
    [IsDomain B] [Algebra A B] [Module.Finite A B] [FaithfulSMul A B] [Field K] [Field L]
    [Algebra A K] [IsFractionRing A K] [Algebra B L] [IsFractionRing B L] [Algebra K L]
    [Algebra A L] [IsScalarTower A K L] [IsScalarTower A B L] [CharZero K] :
    ∃ θ : B, IntermediateField.adjoin K {algebraMap B L θ} = ⊤ := by
  have hloc : IsLocalization (Algebra.algebraMapSubmonoid B (nonZeroDivisors A)) L :=
    Algebra.IsAlgebraic.instIsLocalizationAlgebraMapSubmonoidNonZeroDivisors A B L
  have hfin : Module.Finite K L :=
    Module.Finite.of_isLocalization A B (nonZeroDivisors A)
  have hsep : Algebra.IsSeparable K L := inferInstance
  obtain ⟨θ0, hθ0⟩ := Field.exists_primitive_element K L
  obtain ⟨⟨b, ⟨s, hs⟩⟩, hbs⟩ := IsLocalization.surj
    (Algebra.algebraMapSubmonoid B (nonZeroDivisors A)) θ0
  obtain ⟨a, ha, rfl⟩ := hs
  refine ⟨b, ?_⟩
  have haK : algebraMap A K a ≠ 0 := by
    have : a ≠ 0 := nonZeroDivisors.ne_zero ha
    simpa using (IsFractionRing.injective A K).ne this
  have : algebraMap B L b = algebraMap A K a • θ0 := by
    simp only at hbs
    rw [← hbs, Algebra.smul_def, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
      mul_comm]
  rw [this, adjoin_smul_eq _ _ haK]
  exact hθ0

end KLOS.Split.L1

end
