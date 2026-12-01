module

public import Mathlib.RingTheory.ClassGroup.Basic
public import Mathlib.RingTheory.FractionalIdeal.Operations

set_option maxSynthPendingDepth 3

/-!
# Algebra of invertible ideals (node L-P tools)
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

/-- An invertible ideal can be cancelled: `a 𝔞 ⊆ N 𝔞` implies `N ∣ a`. -/
theorem dvd_of_span_mul_le {R : Type*} [CommRing R] [IsDomain R] (𝔞 : Ideal R)
    (h : IsUnit (𝔞 : FractionalIdeal (nonZeroDivisors R) (FractionRing R))) (a N : R)
    (hle : Ideal.span {a} * 𝔞 ≤ Ideal.span {N} * 𝔞) : N ∣ a := by
  obtain ⟨u, hu⟩ := h
  have h1 : ((Ideal.span {a} * 𝔞 : Ideal R) : FractionalIdeal (nonZeroDivisors R) (FractionRing R))
      ≤ ((Ideal.span {N} * 𝔞 : Ideal R) : FractionalIdeal (nonZeroDivisors R) (FractionRing R)) :=
    (FractionalIdeal.coeIdeal_le_coeIdeal (FractionRing R)).mpr hle
  rw [FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_mul, ← hu] at h1
  have h2 : ((Ideal.span {a} : Ideal R) : FractionalIdeal (nonZeroDivisors R) (FractionRing R)) *
      ↑u * ↑(u⁻¹) ≤ ((Ideal.span {N} : Ideal R) : FractionalIdeal (nonZeroDivisors R)
        (FractionRing R)) * ↑u * ↑(u⁻¹) := by gcongr
  simp only [mul_assoc, Units.mul_inv, mul_one] at h2
  have h3 : Ideal.span {a} ≤ Ideal.span {N} := (FractionalIdeal.coeIdeal_le_coeIdeal (FractionRing R)).mp h2
  exact Ideal.span_singleton_le_span_singleton.mp h3

end RamanujanPetersson
