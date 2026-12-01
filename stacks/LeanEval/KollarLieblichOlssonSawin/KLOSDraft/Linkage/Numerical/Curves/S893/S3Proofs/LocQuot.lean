module

public import Mathlib

set_option maxSynthPendingDepth 3

/-!
# S3: inverting an element that is already a unit modulo an ideal does not change the quotient
-/

@[expose] public noncomputable section

universe u

namespace KLOS.S893.S3

section
variable {R : Type u} [CommRing R] (s : R) (I : Ideal R) (R' : Type u) [CommRing R']
  [Algebra R R'] [IsLocalization.Away s R']

/-- If `s` is a unit modulo `I`, then `R/I → R_s/I R_s` is bijective. -/
theorem bijective_quotientMap_away (t : R) (ht : s * t - 1 ∈ I) :
    Function.Bijective (Ideal.quotientMap (I.map (algebraMap R R')) (algebraMap R R')
      Ideal.le_comap_map) := by
  have hpow : ∀ N : ℕ, (s * t) ^ N - 1 ∈ I := by
    intro N
    have h1 : Ideal.Quotient.mk I (s * t) = 1 := by
      rw [← map_one (Ideal.Quotient.mk I)]; exact Ideal.Quotient.eq.2 ht
    rw [← Ideal.Quotient.eq]
    rw [map_pow, h1, one_pow, map_one]
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.quotientMap_mk, Ideal.Quotient.eq_zero_iff_mem,
      IsLocalization.mem_map_algebraMap_iff (Submonoid.powers s)] at hx
    obtain ⟨⟨i, m⟩, hm⟩ := hx
    simp only at hm
    rw [← map_mul] at hm
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers s) R').1 hm
    obtain ⟨b, hb⟩ := m.2
    obtain ⟨a, ha⟩ := c.2
    have h1 : r * s ^ (a + b) ∈ I := by
      have : s ^ a * (r * s ^ b) = s ^ a * (i : R) := by
        have := hc; simp only [← hb, ← ha] at this; exact this
      have h2 : s ^ a * (r * s ^ b) ∈ I := by rw [this]; exact I.mul_mem_left _ i.2
      have : r * s ^ (a + b) = s ^ a * (r * s ^ b) := by ring
      rwa [this]
    rw [Ideal.Quotient.eq_zero_iff_mem]
    have h3 : r * (s * t) ^ (a + b) ∈ I := by
      have : r * (s * t) ^ (a + b) = (r * s ^ (a + b)) * t ^ (a + b) := by ring
      rw [this]; exact I.mul_mem_right _ h1
    have h4 : r * ((s * t) ^ (a + b) - 1) ∈ I := I.mul_mem_left _ (hpow _)
    have : r = r * (s * t) ^ (a + b) - r * ((s * t) ^ (a + b) - 1) := by ring
    rw [this]; exact I.sub_mem h3 h4
  · intro y
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨⟨r, m⟩, hz⟩ := IsLocalization.surj (Submonoid.powers s) z
    obtain ⟨k, hk⟩ := m.2
    refine ⟨Ideal.Quotient.mk I (r * t ^ k), ?_⟩
    rw [Ideal.quotientMap_mk]
    apply Ideal.Quotient.eq.2
    simp only at hz
    have h5 : algebraMap R R' (r * t ^ k) - z = z * algebraMap R R' ((s * t) ^ k - 1) := by
      rw [map_mul, ← hz, ← hk]
      simp only [map_sub, map_pow, map_mul, map_one]
      ring
    rw [h5]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hpow k))

end

end KLOS.S893.S3

end
