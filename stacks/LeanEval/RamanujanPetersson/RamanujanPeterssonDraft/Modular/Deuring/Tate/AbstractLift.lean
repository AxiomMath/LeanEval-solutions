module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.Tate.AbstractCyclic

set_option maxSynthPendingDepth 3

/-!
# Lifting cyclicity from `G[ℓ]` to `G[ℓ^k]` (abstract part of L10′-5′)
-/

@[expose] public section

namespace RamanujanPetersson

namespace Cyc

variable {G : Type*} [AddCommGroup G] {R : Type*} [Ring R] (ρ : R →+* AddMonoid.End G) (ℓ : ℕ)

theorem exists_pow_smul_eq (hdiv : ∀ x : G, ∃ y, ℓ • y = x) (n : ℕ) (x : G) :
    ∃ y, ℓ ^ n • y = x := by
  induction n generalizing x with
  | zero => exact ⟨x, by simp⟩
  | succ n ih =>
    obtain ⟨z, hz⟩ := hdiv x
    obtain ⟨y, hy⟩ := ih z
    exact ⟨y, by rw [pow_succ', mul_smul, hy, hz]⟩

/-- **Abstract L10′-5′.** -/
theorem exists_cyclic_pow (hdiv : ∀ x : G, ∃ y, ℓ • y = x) {v : G} (hv0 : ℓ • v = 0)
    (hv : ∀ w : G, ℓ • w = 0 → ∃ r : R, ρ r v = w) (k : ℕ) :
    ∃ m : G, ℓ ^ k • m = 0 ∧ ∀ w : G, ℓ ^ k • w = 0 → ∃ r : R, ρ r m = w := by
  rcases k with _ | k'
  · exact ⟨0, by simp, fun w hw => ⟨0, by simpa using hw.symm⟩⟩
  obtain ⟨m, hm⟩ := exists_pow_smul_eq ℓ hdiv k' v
  refine ⟨m, ?_, ?_⟩
  · rw [pow_succ', mul_smul, hm, hv0]
  have key : ∀ j d : ℕ, k' + 1 = j + d → ∀ w : G, ℓ ^ j • w = 0 → ∃ r : R, ρ r (ℓ ^ d • m) = w := by
    intro j
    induction j with
    | zero =>
      intro d hd w hw
      exact ⟨0, by simpa using hw.symm⟩
    | succ j ih =>
      intro d hd w hw
      have hd' : k' + 1 = j + (d + 1) := by omega
      have hw' : ℓ ^ j • (ℓ • w) = 0 := by rw [← mul_smul, ← pow_succ]; exact hw
      obtain ⟨r, hr⟩ := ih (d + 1) hd' (ℓ • w) hw'
      have h1 : ℓ • (w - ρ r (ℓ ^ d • m)) = 0 := by
        have : ℓ ^ (d + 1) • m = ℓ • (ℓ ^ d • m) := by rw [pow_succ', mul_smul]
        rw [smul_sub, ← map_nsmul (ρ r), ← this, hr, sub_self]
      obtain ⟨r', hr'⟩ := hv _ h1
      have hvj : v = ℓ ^ j • (ℓ ^ d • m) := by rw [← mul_smul, ← pow_add, ← hm]; congr 2; omega
      refine ⟨r + ℓ ^ j • r', ?_⟩
      have e : (ρ (ℓ ^ j • r')) (ℓ ^ d • m) = ρ r' v := by
        rw [hvj, map_nsmul ρ, map_nsmul (ρ r')]
        rfl
      rw [map_add]
      show ρ r (ℓ ^ d • m) + ρ (ℓ ^ j • r') (ℓ ^ d • m) = w
      rw [e, hr']
      abel
  exact fun w hw => by simpa using key (k' + 1) 0 (by omega) w hw

end Cyc

end RamanujanPetersson
