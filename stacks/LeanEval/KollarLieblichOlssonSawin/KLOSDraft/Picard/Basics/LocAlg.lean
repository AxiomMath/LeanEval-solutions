module

public import Mathlib

set_option maxSynthPendingDepth 3

/-!
# Extension of an infimum of ideals along a localization at one element

Used to show that the ideals `⨅_Z {a | ord_Z a ≥ D_Z}` form an ideal sheaf.
-/

@[expose] public noncomputable section

namespace KLOS

open Ideal

theorem map_iInf_away {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] (f : A)
    [IsLocalization.Away f B] {ι : Type*} (J : ι → Ideal A) (J' : ι → Ideal B)
    (hfin : {i | J i ≠ ⊤}.Finite)
    (h : ∀ i, J i = comap (algebraMap A B) (J' i) ∨ (J' i = ⊤ ∧ ∃ k : ℕ, f ^ k ∈ J i)) :
    map (algebraMap A B) (⨅ i, J i) = ⨅ i, J' i := by
  classical
  apply le_antisymm
  · refine le_iInf fun i => ?_
    rw [map_le_iff_le_comap]
    rcases h i with h1 | ⟨h2, -⟩
    · rw [← h1]; exact iInf_le _ i
    · rw [h2]; simp
  · intro b hb
    obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, hab⟩ := IsLocalization.surj (Submonoid.powers f) b
    simp only [map_pow] at hab
    have hex : ∀ i, ∃ k : ℕ, a * f ^ k ∈ J i := by
      intro i
      rcases h i with h1 | ⟨-, k, hk⟩
      · refine ⟨0, ?_⟩
        rw [h1, mem_comap]
        simp only [pow_zero, mul_one]
        rw [← hab]
        exact Ideal.mul_mem_right _ _ ((Submodule.mem_iInf _).mp hb i)
      · exact ⟨k, Ideal.mul_mem_left _ _ hk⟩
    choose k hk using hex
    set N := hfin.toFinset.sup k with hN
    have hx : a * f ^ N ∈ ⨅ i, J i := by
      rw [Submodule.mem_iInf]
      intro i
      by_cases hi : J i = ⊤
      · rw [hi]; trivial
      · have hle : k i ≤ N := Finset.le_sup (f := k) (by simpa using hi)
        have : a * f ^ N = (a * f ^ k i) * f ^ (N - k i) := by
          rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hle]
        rw [this]
        exact Ideal.mul_mem_right _ _ (hk i)
    have hb' : b = algebraMap A B (a * f ^ N) * (IsLocalization.Away.invSelf f) ^ (n + N) := by
      have hu : algebraMap A B f * IsLocalization.Away.invSelf f = 1 :=
        IsLocalization.Away.mul_invSelf f
      have h1 : b * algebraMap A B f ^ n = algebraMap A B a := hab
      calc b = b * (algebraMap A B f * IsLocalization.Away.invSelf f) ^ (n + N) := by
            rw [hu, one_pow, mul_one]
        _ = _ := by
            rw [mul_pow, pow_add, map_mul, map_pow, ← h1]
            ring
    rw [hb']
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hx)
/-- Extension along a localization commutes with infima of contracted ideals. -/
theorem map_iInf_of_comap_eq {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (S : Submonoid A) [IsLocalization S B] {ι : Type*} (J : ι → Ideal A) (J' : ι → Ideal B)
    (h : ∀ i, J i = comap (algebraMap A B) (J' i)) :
    map (algebraMap A B) (⨅ i, J i) = ⨅ i, J' i := by
  apply le_antisymm
  · refine le_iInf fun i => ?_
    rw [map_le_iff_le_comap, ← h i]
    exact iInf_le _ i
  · intro b hb
    obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq S b
    have ha : a ∈ ⨅ i, J i := by
      rw [Submodule.mem_iInf]
      intro i
      rw [h i, mem_comap]
      have := Ideal.mul_mem_right (algebraMap A B s) _ ((Submodule.mem_iInf _).mp hb i)
      rwa [IsLocalization.mk'_spec] at this
    rw [IsLocalization.mk'_eq_mul_mk'_one]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ha)

end KLOS

end
