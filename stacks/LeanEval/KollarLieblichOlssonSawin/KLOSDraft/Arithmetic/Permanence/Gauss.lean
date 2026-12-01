module

public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal

set_option maxSynthPendingDepth 3

/-!
# Clearing denominators to a primitive polynomial
-/

@[expose] public noncomputable section

open Polynomial

namespace KLOS

variable {R F : Type*} [CommRing R] [IsDomain R] [IsGCDMonoid R] [Field F] [Algebra R F]
  [IsFractionRing R F]

theorem exists_primitive_scalar_multiple (p : F[X]) (hp : p ≠ 0) :
    ∃ f : R[X], f.IsPrimitive ∧ ∃ u : F, u ≠ 0 ∧ f.map (algebraMap R F) = C u * p := by
  letI : NormalizedGCDMonoid R := Classical.choice inferInstance
  obtain ⟨b, hb, hmap⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) p
  set f0 := IsLocalization.integerNormalization (nonZeroDivisors R) p with hf0
  have hinj : Function.Injective (algebraMap R F) := IsFractionRing.injective R F
  have hb0 : algebraMap R F b ≠ 0 :=
    (map_ne_zero_iff _ hinj).mpr (nonZeroDivisors.ne_zero hb)
  have hbp : b • p = C (algebraMap R F b) * p := by
    rw [Algebra.smul_def]; rfl
  have hf00 : f0 ≠ 0 := by
    intro h; rw [h, Polynomial.map_zero, hbp] at hmap
    exact hp ((mul_eq_zero.mp hmap.symm).resolve_left (by simpa using hb0))
  have hc0 : f0.content ≠ 0 := by simpa [Polynomial.content_eq_zero_iff] using hf00
  have hcF : algebraMap R F f0.content ≠ 0 := (map_ne_zero_iff _ hinj).mpr hc0
  refine ⟨f0.primPart, f0.isPrimitive_primPart, algebraMap R F b / algebraMap R F f0.content,
    div_ne_zero hb0 hcF, ?_⟩
  have h1 : f0.map (algebraMap R F) = C (algebraMap R F f0.content) * f0.primPart.map (algebraMap R F) := by
    conv_lhs => rw [Polynomial.eq_C_content_mul_primPart f0]
    simp
  rw [hmap, hbp] at h1
  refine (mul_left_cancel₀ (by simpa using hcF : C (algebraMap R F f0.content) ≠ 0) ?_).symm
  rw [← h1, ← mul_assoc, ← C_mul, mul_div_cancel₀ _ hcF]

end KLOS

end
