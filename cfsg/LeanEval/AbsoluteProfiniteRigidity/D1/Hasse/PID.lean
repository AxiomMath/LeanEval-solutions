module

public import LeanEval.AbsoluteProfiniteRigidity.D1.Defs
public import LeanEval.AbsoluteProfiniteRigidity.Eisenstein
public import LeanEval.AbsoluteProfiniteRigidity.EisensteinEuclidean

/-!
# HAS: `ℤ[ω]` is a PID (hence a UFD), from the Euclidean norm of `EisensteinEuclidean`

Blueprint node HAS (auxiliary; type number one in D1.c). Main results: `isPrincipalIdealRing_𝓞` and the `UniqueFactorizationMonoid` instance. Reference: Bridson–McReynolds–Reid–Spitler, *Absolute profinite rigidity and hyperbolic geometry*, Ann. Math. 192 (2020), Example 4.12.
-/

@[expose] public section

set_option autoImplicit false

namespace AbsoluteProfiniteRigidity.Submission.D1

/-- `𝓞 = ℤ[ω]` is a principal ideal ring (Euclidean for the norm). -/
instance isPrincipalIdealRing_𝓞 : IsPrincipalIdealRing 𝓞 := by
  classical
  obtain ⟨ω, hω, huniq⟩ := AbsoluteProfiniteRigidity.Submission.exists_omega
  obtain ⟨N, hN0, hNz, hdiv⟩ :=
    AbsoluteProfiniteRigidity.Submission.exists_euclid_norm ω hω huniq
  refine ⟨fun I => ?_⟩
  by_cases hI : ∀ x ∈ I, x = 0
  · refine ⟨0, ?_⟩
    ext x
    simp only [Submodule.mem_span_singleton, smul_eq_mul]
    constructor
    · intro hx; rw [hI x hx]; exact ⟨0, by simp⟩
    · rintro ⟨r, rfl⟩; simp
  push Not at hI
  have hex : ∃ n : ℕ, ∃ x ∈ I, x ≠ 0 ∧ (N x).toNat = n := by
    obtain ⟨x, hx, hx0⟩ := hI
    exact ⟨_, x, hx, hx0, rfl⟩
  obtain ⟨c, hcI, hc0, hcmin⟩ := (Nat.find_spec hex)
  refine ⟨c, ?_⟩
  ext a
  simp only [Submodule.mem_span_singleton, smul_eq_mul]
  constructor
  · intro ha
    obtain ⟨q, hq⟩ := hdiv a c hc0
    have hmem : a - q * c ∈ I := I.sub_mem ha (I.mul_mem_left q hcI)
    by_cases h0 : a - q * c = 0
    · exact ⟨q, by linear_combination (-1 : 𝓞) * h0⟩
    · exfalso
      have := Nat.find_min' hex ⟨a - q * c, hmem, h0, rfl⟩
      have := hN0 (a - q * c)
      have := hN0 c
      omega
  · rintro ⟨r, rfl⟩
    exact I.mul_mem_left r hcI

/-- `𝓞` is a unique factorization monoid. -/
instance : UniqueFactorizationMonoid 𝓞 := inferInstance

end AbsoluteProfiniteRigidity.Submission.D1
