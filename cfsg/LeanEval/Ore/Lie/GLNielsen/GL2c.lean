module

public import LeanEval.Ore.Lie.GLNielsen.GL2bAux

/-!
# `gl2_factor` (b): explicit witnesses `T = B * E` with `B ~ f`, `E ~ frev f` for `T` = diagonal / `-1 + N`
-/

public section

namespace CFSG.LeanEval.Ore.GLNielsen

open Matrix Polynomial CFSG.LeanEval.Ore.GLCore CFSG.LeanEval.Ore.SUn.Small2

variable {K : Type*} [Field K]

/-- `T = B * E` where `B` has trace `τ`, det `m` and `E` has trace `τ/m`, det `1/m` (both non-scalar) -/
@[expose] def Wit (T : Matrix (Fin 2) (Fin 2) K) (τ m : K) : Prop :=
  ∃ B E : Matrix (Fin 2) (Fin 2) K, T = B * E ∧ (B 0 1 ≠ 0 ∨ B 1 0 ≠ 0) ∧ B.trace = τ ∧ B.det = m ∧
    (E 0 1 ≠ 0 ∨ E 1 0 ≠ 0) ∧ E.trace = τ * m⁻¹ ∧ E.det = m⁻¹

theorem nonscalar_of_or (A : Matrix (Fin 2) (Fin 2) K) (h : A 0 1 ≠ 0 ∨ A 1 0 ≠ 0) :
    ¬ ∃ c : K, A = c • 1 := by
  rintro ⟨c, hc⟩
  have h1 := congrFun (congrFun hc 0) 1
  have h2 := congrFun (congrFun hc 1) 0
  simp at h1 h2
  rcases h with h | h
  · exact h h1
  · exact h h2

theorem wit_diag (l τ m : K) (hl : l ≠ 0) (hll : l * l ≠ 1) (hm : m ≠ 0) :
    Wit !![l, 0; 0, l⁻¹] τ m := by
  have hl1 : l + 1 ≠ 0 := by
    intro h; apply hll; have : l = -1 := by linear_combination h
    rw [this]; ring
  set u := τ / (l + 1) with hu
  set p := τ * l / (l + 1) with hp
  set r := p * u - m with hr
  refine ⟨!![p, 1; r, u], m⁻¹ • !![u * l, -l⁻¹; -r * l, p * l⁻¹], ?_, Or.inl (by simp), ?_, ?_, Or.inl ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply] <;>
      field_simp <;> try ring
  · simp [Matrix.trace_fin_two, hp, hu]; field_simp; try ring
  · simp [Matrix.det_fin_two, hr]
  · simp [hm, hl]
  · simp [Matrix.trace_fin_two, hp, hu]; field_simp; try ring
  · simp [Matrix.det_fin_two, hr]; field_simp; try ring

theorem wit_neg (τ m : K) (h2 : (2 : K) ≠ 0) (hτ : τ ≠ 0) (hm : m ≠ 0) :
    Wit !![-1, 1; 0, -1] τ m := by
  have h4 : (4 : K) ≠ 0 := by simpa [show (4 : K) = 2 * 2 by norm_num] using mul_ne_zero h2 h2
  have h8 : (8 : K) ≠ 0 := by simpa [show (8 : K) = 2 * 2 * 2 by norm_num] using mul_ne_zero (mul_ne_zero h2 h2) h2
  obtain ⟨q, hq⟩ : ∃ q : K, 8 * τ * q = 4 * m - τ * τ := ⟨(4 * m - τ * τ) / (8 * τ), by field_simp⟩
  refine ⟨!![τ / 2, q; -2 * τ, τ / 2], m⁻¹ • !![-(τ / 2), τ / 2 + q; -2 * τ, 2 * τ - τ / 2],
    ?_, Or.inr (by simp [hτ, h2]), ?_, ?_, Or.inr (by simp [hτ, hm, h2]), ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply] <;>
      field_simp <;> (first | ring1 | linear_combination (1 : K) * hq | linear_combination (-1 : K) * hq | linear_combination (2 : K) * hq | linear_combination (-2 : K) * hq | linear_combination (4 : K) * hq | linear_combination (-4 : K) * hq | linear_combination (8 : K) * hq | linear_combination (-8 : K) * hq | linear_combination (16 : K) * hq | linear_combination (-16 : K) * hq | linear_combination (1/2 : K) * hq | linear_combination (-1/2 : K) * hq | linear_combination (1/4 : K) * hq | linear_combination (-1/4 : K) * hq)
  · simp [Matrix.trace_fin_two]; field_simp; try ring
  · simp [Matrix.det_fin_two]; field_simp; (first | ring1 | linear_combination (1 : K) * hq | linear_combination (-1 : K) * hq | linear_combination (2 : K) * hq | linear_combination (-2 : K) * hq | linear_combination (4 : K) * hq | linear_combination (-4 : K) * hq | linear_combination (8 : K) * hq | linear_combination (-8 : K) * hq | linear_combination (16 : K) * hq | linear_combination (-16 : K) * hq | linear_combination (1/2 : K) * hq | linear_combination (-1/2 : K) * hq | linear_combination (1/4 : K) * hq | linear_combination (-1/4 : K) * hq)
  · simp [Matrix.trace_fin_two]; field_simp; try ring
  · simp [Matrix.det_fin_two]; field_simp; (first | ring1 | linear_combination (1 : K) * hq | linear_combination (-1 : K) * hq | linear_combination (2 : K) * hq | linear_combination (-2 : K) * hq | linear_combination (4 : K) * hq | linear_combination (-4 : K) * hq | linear_combination (8 : K) * hq | linear_combination (-8 : K) * hq | linear_combination (16 : K) * hq | linear_combination (-16 : K) * hq | linear_combination (1/2 : K) * hq | linear_combination (-1/2 : K) * hq | linear_combination (1/4 : K) * hq | linear_combination (-1/4 : K) * hq)

end CFSG.LeanEval.Ore.GLNielsen
