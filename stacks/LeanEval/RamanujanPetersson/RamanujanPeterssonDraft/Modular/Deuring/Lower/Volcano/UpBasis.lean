module

public import Mathlib
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.Bridge.QuadOrder

set_option maxSynthPendingDepth 3

/-!
# Volcano, ascending edges: change of basis between orders of the same discriminant
-/

@[expose] public section

namespace RamanujanPetersson.Up

theorem coord_eq {R : Type*} [CommRing R] (ω' : R)
    (hcoord : ∀ z : R, ∃! uv : ℤ × ℤ, z = (uv.1 : R) + (uv.2 : R) * ω') (a b a' b' : ℤ)
    (h : (a : R) + (b : R) * ω' = (a' : R) + (b' : R) * ω') : a = a' ∧ b = b' := by
  have := (hcoord ((a : R) + (b : R) * ω')).unique (y₁ := (a, b)) (y₂ := (a', b')) rfl h
  simpa [Prod.ext_iff] using this

/-- In a domain, if `B ∈ ℤ + ℤ ω'` has the same discriminant as `ω'` (a basis element of the order),
then `{1, B}` is again a basis. -/
theorem coordMap_bijective_of_disc {R : Type*} [CommRing R] [IsDomain R] (ω' B : R) (s' m' s m : ℤ)
    (hω' : ω' ^ 2 = (s' : R) * ω' - (m' : R)) (hB : B ^ 2 = (s : R) * B - (m : R))
    (hdisc : 4 * m - s ^ 2 = 4 * m' - s' ^ 2)
    (hcoord : ∀ z : R, ∃! uv : ℤ × ℤ, z = (uv.1 : R) + (uv.2 : R) * ω') (u3 v3 : ℤ)
    (hB' : B = (u3 : R) + (v3 : R) * ω') : Function.Bijective (coordMap B) := by
  have hsq : (2 * B - (s : R)) ^ 2 = (2 * ω' - (s' : R)) ^ 2 := by
    have h1 : (2 * B - (s : R)) ^ 2 = ((s ^ 2 - 4 * m : ℤ) : R) := by
      push_cast; linear_combination 4 * hB
    have h2 : (2 * ω' - (s' : R)) ^ 2 = ((s' ^ 2 - 4 * m' : ℤ) : R) := by
      push_cast; linear_combination 4 * hω'
    rw [h1, h2]
    congr 1; linarith
  have hv : v3 = 1 ∨ v3 = -1 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
    · have h' : ((2 * u3 - s : ℤ) : R) + ((2 * v3 : ℤ) : R) * ω' =
          ((-s' : ℤ) : R) + ((2 : ℤ) : R) * ω' := by
        push_cast; rw [hB'] at h; linear_combination h
      have := (coord_eq ω' hcoord _ _ _ _ h').2
      left; omega
    · have h' : ((2 * u3 - s : ℤ) : R) + ((2 * v3 : ℤ) : R) * ω' =
          ((s' : ℤ) : R) + ((-2 : ℤ) : R) * ω' := by
        push_cast; rw [hB'] at h; linear_combination h
      have := (coord_eq ω' hcoord _ _ _ _ h').2
      right; omega
  have hv2 : v3 * v3 = 1 := by rcases hv with rfl | rfl <;> norm_num
  have hω'eq : ω' = (v3 : R) * B - ((v3 * u3 : ℤ) : R) := by
    have : ((v3 * v3 : ℤ) : R) = 1 := by rw [hv2]; simp
    push_cast at this ⊢
    rw [hB']; linear_combination (-ω') * this
  refine ⟨fun a b hab => ?_, fun z => ?_⟩
  · obtain ⟨u, v⟩ := a
    obtain ⟨u', v'⟩ := b
    simp only [coordMap] at hab
    rw [hB'] at hab
    have h' : ((u + v * u3 : ℤ) : R) + ((v * v3 : ℤ) : R) * ω' =
        ((u' + v' * u3 : ℤ) : R) + ((v' * v3 : ℤ) : R) * ω' := by
      push_cast; linear_combination hab
    obtain ⟨h1, h2⟩ := coord_eq ω' hcoord _ _ _ _ h'
    have hv0 : v3 ≠ 0 := by rintro rfl; simp at hv2
    have : v = v' := mul_right_cancel₀ hv0 h2
    subst this
    have : u = u' := by linarith
    simp [this]
  · obtain ⟨⟨a, b⟩, hz, -⟩ := hcoord z
    refine ⟨(a - b * (v3 * u3), b * v3), ?_⟩
    simp only [coordMap]
    rw [hz, hω'eq]
    push_cast
    ring

end RamanujanPetersson.Up
