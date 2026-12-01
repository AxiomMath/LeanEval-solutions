module

public import Mathlib

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Linear independence of Frobenius powers

Frobenius powers of linearly independent elements remain linearly independent over a perfect scalar field (`linearIndependent_frobenius_pow`).
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT
open scoped BigOperators

/-- Frobenius preserves independence over a perfect scalar field, even when the
ambient extension is transcendental and need not be a perfect field. -/
theorem linearIndependent_frobenius_pow
    {F K ι : Type*} [Field F] [Field K] [Algebra F K]
    (p n : ℕ) [ExpChar F p] [ExpChar K p] [PerfectRing F p]
    {f : ι → K} (hf : LinearIndependent F f) :
    LinearIndependent F (fun i => f i^(p^n)) := by
  let σ := iterateFrobeniusEquiv F p n
  let τ := iterateFrobenius K p n
  have h := hf.map_of_injective_injectiveₛ σ.symm τ.toAddMonoidHom
    σ.symm.injective τ.injective (by
      intro c x
      simp only [Algebra.smul_def]
      change τ ((algebraMap F K) (σ.symm c) * x) = (algebraMap F K) c * τ x
      rw [map_mul]
      have he : iterateFrobenius F p n (σ.symm c) = c := σ.apply_symm_apply c
      rw [←(algebraMap F K).map_iterateFrobenius p (σ.symm c) n,he])
  change LinearIndependent F (fun i => iterateFrobenius K p n (f i)) at h
  simpa only [iterateFrobenius_def] using h

end ChowlaAndTwinPrimeOverFqT
