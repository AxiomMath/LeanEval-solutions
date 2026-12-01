module

public import LeanEval.Ore.Lie.PSU.Small2.CellOdd.F4Model

/-!
# The `2 × 2` block lemma over the field with four elements (odd `q = 2`, leaf II)

For every block `T_B = [[a, b], [c, d]]` with `T_B + T_B† = y y†` (`σ x = x²`) there is a Hermitian
`R_B = [[r1, x], [σx, r2]]` of determinant 1 with `det (1 + R_B T_B) = 1`.
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

theorem block_F4 : ∀ a b c d y1 y2 : F4, a + a * a = y1 * (y1 * y1) → d + d * d = y2 * (y2 * y2) →
    b + c * c = y1 * (y2 * y2) →
    ∃ r1 r2 x : F4, r1 * r1 = r1 ∧ r2 * r2 = r2 ∧ r1 * r2 + x * (x * x) = 1 ∧
      (1 + r1 * a + x * c) * (1 + (x * x) * b + r2 * d) -
        (r1 * b + x * d) * ((x * x) * a + r2 * c) = 1 := by
  decide

variable {K : Type} [Field K] [Finite K] {σ : K →+* K}

theorem block_exists (hK : Nat.card K = 4) (hσq : ∀ x, σ x = x ^ 2) (a b c d y1 y2 : K)
    (h1 : a + σ a = y1 * σ y1) (h2 : d + σ d = y2 * σ y2) (h3 : b + σ c = y1 * σ y2) :
    ∃ r1 r2 x : K, σ r1 = r1 ∧ σ r2 = r2 ∧ r1 * r2 + x * σ x = 1 ∧
      (1 + r1 * a + x * c) * (1 + σ x * b + r2 * d) -
        (r1 * b + x * d) * (σ x * a + r2 * c) = 1 := by
  haveI := Fintype.ofFinite K
  have hcard : Fintype.card K = Fintype.card F4 := by
    rw [Fintype.card_eq_nat_card, hK]; decide
  let e : K ≃+* F4 := FiniteField.ringEquivOfCardEq hcard
  have hs : ∀ t : K, e (σ t) = e t * e t := fun t => by rw [hσq, pow_two, map_mul]
  have t1 := congrArg e h1
  have t2 := congrArg e h2
  have t3 := congrArg e h3
  simp only [map_add, map_mul, hs] at t1 t2 t3
  obtain ⟨r1, r2, x, e1, e2, e3, e4⟩ := block_F4 (e a) (e b) (e c) (e d) (e y1) (e y2) t1 t2 t3
  refine ⟨e.symm r1, e.symm r2, e.symm x, ?_, ?_, ?_, ?_⟩
  · apply e.injective; rw [hs]; simpa using e1
  · apply e.injective; rw [hs]; simpa using e2
  · apply e.injective
    simp only [map_add, map_mul, hs, RingEquiv.apply_symm_apply, map_one]
    exact e3
  · apply e.injective
    simp only [map_add, map_sub, map_mul, hs, RingEquiv.apply_symm_apply, map_one]
    exact e4

end CFSG.LeanEval.Ore.SUn.Cell
