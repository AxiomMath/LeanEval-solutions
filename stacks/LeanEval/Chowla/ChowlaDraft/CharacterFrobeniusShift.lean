module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.CharacterProduct
public import LeanEval.Chowla.ChowlaDraft.SquarefreeFrobenius

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-! Remove a characteristic-power parameter from a quadratic character sum. -/

namespace ChowlaAndTwinPrimeOverFqT

open scoped Polynomial BigOperators

variable {F T : Type*} [Field F] [Finite F] [CommRing T]
    {p : ℕ} [Fact p.Prime] [CharP F p]

/-- Every translated `p`-th-power parameter modulo a squarefree polynomial is a translated
linear parameter after applying a quadratic character in odd characteristic. -/
theorem exists_quadratic_character_frobenius_shift {E : F[X]} (hE : Squarefree E)
    (hp : Odd p) (χ : MulChar (F[X] ⧸ Ideal.span {E}) T) (hχ : χ.IsQuadratic)
    (a : F[X]) : ∃ w : F[X], ∀ s : F[X],
      χ (Ideal.Quotient.mk (Ideal.span {E}) (a + s ^ p)) =
        χ (Ideal.Quotient.mk (Ideal.span {E}) (w + s)) := by
  let π := Ideal.Quotient.mk (Ideal.span {E})
  obtain ⟨y, hy⟩ := (bijective_pow_quotient_span_squarefree (p := p) hE).surjective (π a)
  obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective y
  have hwp : π w ^ p = π a := by rw [show π w = y from hw]; exact hy
  refine ⟨w, ?_⟩
  intro s
  have he : π (a + s ^ p) = π (w + s) ^ p := by
    rw [← map_pow, add_pow_char w s p]
    simp only [map_add, map_pow, hwp]
  rw [show Ideal.Quotient.mk (Ideal.span {E}) = π from rfl, he]
  exact quadratic_mulChar_apply_pow_odd hχ hp _

/-- The same single translation identifies every degree-bounded character sum. -/
theorem exists_quadratic_character_frobenius_shift_tsum
    [TopologicalSpace T] {E : F[X]} (hE : Squarefree E) (hp : Odd p)
    (χ : MulChar (F[X] ⧸ Ideal.span {E}) T) (hχ : χ.IsQuadratic) (a : F[X]) :
    ∃ w : F[X], ∀ t : ℕ,
      (∑' s : Polynomial.degreeLT F t,
        χ (Ideal.Quotient.mk (Ideal.span {E}) (a + (s : F[X]) ^ p))) =
      ∑' s : Polynomial.degreeLT F t,
        χ (Ideal.Quotient.mk (Ideal.span {E}) (w + (s : F[X]))) := by
  obtain ⟨w, hw⟩ := exists_quadratic_character_frobenius_shift hE hp χ hχ a
  exact ⟨w, fun t => tsum_congr (fun s => hw s.val)⟩

end ChowlaAndTwinPrimeOverFqT
