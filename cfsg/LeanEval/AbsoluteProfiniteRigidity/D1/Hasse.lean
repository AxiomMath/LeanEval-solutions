module

public import LeanEval.AbsoluteProfiniteRigidity.D1.Hasse.Descent

/-!
# D1 node HAS: Hasse principle for conics over `ℚ(√-3)` (replaces class field theory in BMRS
Example 4.12)

Blueprint node HAS (D1.c). Main result: `hasse_conic`. Reference: Bridson–McReynolds–Reid–Spitler, *Absolute profinite rigidity and hyperbolic geometry*, Ann. Math. 192 (2020), Example 4.12. Proof ingredients are in `Hasse/*`.

Suggested route: Legendre-style descent or Minkowski's theorem over the Euclidean ring `ℤ[ω]`
(reduce to `a, b` squarefree and coprime; local solvability gives `a` a square mod `b`, etc.).
All finite places are assumed (the complex place is automatic).
-/

@[expose] public section

set_option autoImplicit false

namespace AbsoluteProfiniteRigidity.Submission.D1

open IsDedekindDomain

/-- The Hasse principle for `a x² + b y² = z²` with `a, b ∈ ℤ[ω]` squarefree (the core, to be
proved by Legendre descent / Minkowski over the Euclidean ring `ℤ[ω]`). Local solvability at
finite places `𝔭 ∣ b` gives `a` a square mod `𝔭` (and symmetrically); at `𝔭 ∣ 2` it needs
separate care (`2` is inert, residue field `𝔽₄`). -/
theorem hasse_conic_integral (a b : 𝓞) (ha : a ≠ 0) (hb : b ≠ 0) (ha' : Squarefree a)
    (hb' : Squarefree b)
    (hloc : ∀ v : HeightOneSpectrum 𝓞, ∃ x y z : HeightOneSpectrum.adicCompletion KK v,
      (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ (((a : KK) : HeightOneSpectrum.adicCompletion KK v)) * x ^ 2 +
        (((b : KK) : HeightOneSpectrum.adicCompletion KK v)) * y ^ 2 = z ^ 2) :
    ∃ x y z : KK, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ (a : KK) * x ^ 2 + (b : KK) * y ^ 2 = z ^ 2 :=
  descent _ a b ha hb ha' hb' le_rfl hloc

/-- Hasse principle for conics over `ℚ(√-3)`: if `a x² + b y² = z²` has a nontrivial solution in every completion `K_v`, it has one in `KK`. -/
theorem hasse_conic (a b : KK) (ha : a ≠ 0) (hb : b ≠ 0)
    (hloc : ∀ v : HeightOneSpectrum 𝓞, ∃ x y z : HeightOneSpectrum.adicCompletion KK v,
      (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ (a : HeightOneSpectrum.adicCompletion KK v) * x ^ 2 +
        (b : HeightOneSpectrum.adicCompletion KK v) * y ^ 2 = z ^ 2) :
    ∃ x y z : KK, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ a * x ^ 2 + b * y ^ 2 = z ^ 2 := by
  obtain ⟨a', s, ha0, ha1, hs, rfl⟩ := exists_sqfree_rep a ha
  obtain ⟨b', t, hb0, hb1, ht, rfl⟩ := exists_sqfree_rep b hb
  have key : ∀ (v : HeightOneSpectrum 𝓞) (c : KK),
      (c : HeightOneSpectrum.adicCompletion KK v) =
        algebraMap KK (HeightOneSpectrum.adicCompletion KK v) c := fun _ _ => rfl
  have hs' : ∀ v : HeightOneSpectrum 𝓞,
      algebraMap KK (HeightOneSpectrum.adicCompletion KK v) s ≠ 0 := fun v =>
    (map_ne_zero _).2 hs
  have ht' : ∀ v : HeightOneSpectrum 𝓞,
      algebraMap KK (HeightOneSpectrum.adicCompletion KK v) t ≠ 0 := fun v =>
    (map_ne_zero _).2 ht
  obtain ⟨x, y, z, hne, hxyz⟩ := hasse_conic_integral a' b' ha0 hb0 ha1 hb1 (by
    intro v
    obtain ⟨x, y, z, hne, h⟩ := hloc v
    refine ⟨algebraMap KK (HeightOneSpectrum.adicCompletion KK v) s * x,
      algebraMap KK (HeightOneSpectrum.adicCompletion KK v) t * y, z, ?_, ?_⟩
    · rcases hne with h1 | h1 | h1
      · exact Or.inl (mul_ne_zero (hs' v) h1)
      · exact Or.inr (Or.inl (mul_ne_zero (ht' v) h1))
      · exact Or.inr (Or.inr h1)
    · simp only [key, map_mul, map_pow] at h ⊢
      rw [← h]; ring)
  refine ⟨x / s, y / t, z, ?_, ?_⟩
  · rcases hne with h1 | h1 | h1
    · exact Or.inl (div_ne_zero h1 hs)
    · exact Or.inr (Or.inl (div_ne_zero h1 ht))
    · exact Or.inr (Or.inr h1)
  · rw [← hxyz]; field_simp

end AbsoluteProfiniteRigidity.Submission.D1
