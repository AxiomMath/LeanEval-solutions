module

public import LeanEval.NikolovSegal.Inputs.APRMS.Forms.Orbit2a.Reduce

/-!
# O2b, combinatorial core

`G`-conjugacy of subalgebras, and the counting principle: if the members of `𝒞` are sorted into
`N` types such that among any three members of the same type two are `G`-conjugate, then `𝒞` lies
in at most `2 N` orbits.
-/

@[expose] public section

namespace NikolovSegal.MS.Forms

open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K] [Fintype K]

/-- `D` is the `G`-conjugate of `C`. -/
def GConj (G : Subgroup (GL ι K)) (C D : Subalgebra K (Matrix ι ι K)) : Prop :=
  ∃ g ∈ G, (D : Set (Matrix ι ι K)) = conjSet g C

/-- **Counting principle.** -/
theorem algOrbitBound_of_three {G : Subgroup (GL ι K)} {𝒞 : Set (Subalgebra K (Matrix ι ι K))}
    {N : ℕ} (t : Subalgebra K (Matrix ι ι K) → ℕ) (ht : ∀ C ∈ 𝒞, t C < N)
    (h3 : ∀ C₁ ∈ 𝒞, ∀ C₂ ∈ 𝒞, ∀ C₃ ∈ 𝒞, t C₁ = t C₂ → t C₂ = t C₃ →
      GConj G C₁ C₂ ∨ GConj G C₁ C₃ ∨ GConj G C₂ C₃) :
    AlgOrbitBound G 𝒞 (2 * N) := by
  classical
  let p0 : ℕ → Subalgebra K (Matrix ι ι K) := fun k =>
    if h : ∃ C ∈ 𝒞, t C = k then h.choose else ⊥
  let p1 : ℕ → Subalgebra K (Matrix ι ι K) := fun k =>
    if h : ∃ C ∈ 𝒞, t C = k ∧ ¬ GConj G (p0 k) C then h.choose else ⊥
  let f : Fin N × Fin 2 → Subalgebra K (Matrix ι ι K) := fun x =>
    if x.2 = 0 then p0 x.1 else p1 x.1
  refine ⟨Set.range f, ?_, ?_⟩
  · calc Nat.card (Set.range f) ≤ Nat.card (Fin N × Fin 2) := Finite.card_range_le f
      _ = 2 * N := by simp [Nat.card_eq_fintype_card, mul_comm]
  · intro C hC
    have hex : ∃ C' ∈ 𝒞, t C' = t C := ⟨C, hC, rfl⟩
    have hp0 : ∀ k, (∃ C ∈ 𝒞, t C = k) → p0 k ∈ 𝒞 ∧ t (p0 k) = k := fun k h => by
      simp only [p0, dif_pos h]; exact h.choose_spec
    have h0 := hp0 (t C) hex
    by_cases hc : GConj G (p0 (t C)) C
    · obtain ⟨g, hg, hgc⟩ := hc
      exact ⟨p0 (t C), ⟨(⟨t C, ht C hC⟩, 0), by simp [f]⟩, g, hg, hgc⟩
    · have hex1 : ∃ C' ∈ 𝒞, t C' = t C ∧ ¬ GConj G (p0 (t C)) C' := ⟨C, hC, rfl, hc⟩
      have hp1 : ∀ k, (∃ C ∈ 𝒞, t C = k ∧ ¬ GConj G (p0 k) C) →
          p1 k ∈ 𝒞 ∧ t (p1 k) = k ∧ ¬ GConj G (p0 k) (p1 k) := fun k h => by
        simp only [p1, dif_pos h]; exact h.choose_spec
      have h1 := hp1 (t C) hex1
      rcases h3 _ h0.1 _ h1.1 _ hC (h0.2.trans h1.2.1.symm) h1.2.1 with h | h | h
      · exact absurd h h1.2.2
      · exact absurd h hc
      · obtain ⟨g, hg, hgc⟩ := h
        exact ⟨p1 (t C), ⟨(⟨t C, ht C hC⟩, 1), by simp [f]⟩, g, hg, hgc⟩

end NikolovSegal.MS.Forms
