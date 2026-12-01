module

public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Auxiliary lemmas for `PSL_2`

Explicit commutators in `SL₂(K)`, cyclic (non-scalar) matrices with given trace, and
conjugacy of elements of equal trace.
-/

public section

namespace CFSG.LeanEval.Ore

open Matrix

variable {K : Type*} [Field K]

/-- Conjugation of `SL₂(K)` by an invertible matrix. -/
@[expose] noncomputable def conjSL2 (P : Matrix (Fin 2) (Fin 2) K) (hP : IsUnit P.det) :
    SpecialLinearGroup (Fin 2) K →* SpecialLinearGroup (Fin 2) K where
  toFun g := ⟨P * g.1 * P⁻¹, by
    have h : P.det * (P⁻¹).det = 1 := by rw [← det_mul, mul_nonsing_inv P hP, det_one]
    rw [det_mul, det_mul, g.2]
    linear_combination h⟩
  map_one' := by
    apply Subtype.ext
    simp [mul_nonsing_inv P hP]
  map_mul' g h := by
    apply Subtype.ext
    have := nonsing_inv_mul P hP
    show P * (g.1 * h.1) * P⁻¹ = (P * g.1 * P⁻¹) * (P * h.1 * P⁻¹)
    calc P * (g.1 * h.1) * P⁻¹ = P * g.1 * (P⁻¹ * P) * h.1 * P⁻¹ := by
          rw [this]; simp [Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]

lemma conjSL2_val (P : Matrix (Fin 2) (Fin 2) K) (hP : IsUnit P.det)
    (g : SpecialLinearGroup (Fin 2) K) :
    (conjSL2 P hP g).1 = P * g.1 * P⁻¹ := rfl

lemma comm_val (A B : SpecialLinearGroup (Fin 2) K) :
    (A * B * A⁻¹ * B⁻¹).1 = A.1 * B.1 * adjugate A.1 * adjugate B.1 := by
  simp [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv, Matrix.mul_assoc]

lemma exists_commutator (a t : K) (ha : a ≠ 0) (ha2 : a ^ 2 ≠ 1) :
    ∃ A B : SpecialLinearGroup (Fin 2) K,
      (A * B * A⁻¹ * B⁻¹).1 0 1 ≠ 0 ∧ Matrix.trace (A * B * A⁻¹ * B⁻¹).1 = t := by
  have hd : a - a⁻¹ ≠ 0 := by
    intro h
    apply ha2
    field_simp at h
    linear_combination h
  set m : K := (2 - t) / (a - a⁻¹) ^ 2 with hm
  obtain ⟨A, hA⟩ : ∃ A : SpecialLinearGroup (Fin 2) K, A.1 = !![a, 0; 0, a⁻¹] :=
    ⟨⟨!![a, 0; 0, a⁻¹], by simp [det_fin_two, ha]⟩, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : SpecialLinearGroup (Fin 2) K, B.1 = !![1, 1; m, 1 + m] :=
    ⟨⟨!![1, 1; m, 1 + m], by simp [det_fin_two]⟩, rfl⟩
  refine ⟨A, B, ?_, ?_⟩
  · rw [comm_val, hA, hB]
    simp only [adjugate_fin_two, Matrix.mul_fin_two]
    simp
    rw [mul_inv_cancel₀ ha]
    intro h
    apply ha2
    linear_combination h
  · rw [comm_val, hA, hB]
    simp only [adjugate_fin_two, Matrix.mul_fin_two, trace_fin_two]
    simp
    have hab : a * a⁻¹ = 1 := mul_inv_cancel₀ ha
    have hmm : m * (a - a⁻¹) ^ 2 = 2 - t := by rw [hm]; field_simp
    linear_combination (-1) * hmm + 2 * hab

lemma exists_cyclic (a b c d : K) (hdet : a * d - b * c = 1) (hx : b ≠ 0 ∨ c ≠ 0 ∨ a ≠ d) :
    ∃ P : Matrix (Fin 2) (Fin 2) K, IsUnit P.det ∧
      !![a, b; c, d] * P = P * !![0, -1; 1, a + d] := by
  rcases em (c ≠ 0) with hc | hc
  · refine ⟨!![1, a; 0, c], ?_, ?_⟩
    · simpa [det_fin_two] using hc
    · simp only [Matrix.mul_fin_two]
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> first | ring1 | linear_combination hdet | linear_combination (-1 : K) * hdet
  rcases em (b ≠ 0) with hb | hb
  · refine ⟨!![0, b; 1, d], ?_, ?_⟩
    · simpa [det_fin_two] using hb
    · simp only [Matrix.mul_fin_two]
      push Not at hc
      subst hc
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> first | ring1 | linear_combination hdet | linear_combination (-1 : K) * hdet
  · push Not at hb hc
    have had : a ≠ d := by
      rcases hx with h | h | h
      · exact absurd hb h
      · exact absurd hc h
      · exact h
    subst hb hc
    refine ⟨!![1, a; 1, d], ?_, ?_⟩
    · simp [det_fin_two]
      exact sub_ne_zero.mpr (Ne.symm had)
    · simp only [Matrix.mul_fin_two]
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> first | ring1 | linear_combination hdet | linear_combination (-1 : K) * hdet

lemma exists_cyclic_sl (g : SpecialLinearGroup (Fin 2) K)
    (hg : g.1 0 1 ≠ 0 ∨ g.1 1 0 ≠ 0 ∨ g.1 0 0 ≠ g.1 1 1) :
    ∃ P : Matrix (Fin 2) (Fin 2) K, IsUnit P.det ∧
      g.1 * P = P * !![0, -1; 1, Matrix.trace g.1] := by
  have hdet := g.2
  rw [det_fin_two] at hdet
  have := exists_cyclic (g.1 0 0) (g.1 0 1) (g.1 1 0) (g.1 1 1) hdet hg
  rw [← Matrix.eta_fin_two g.1] at this
  rw [trace_fin_two]
  exact this

lemma conj_eq_of_trace (g h : SpecialLinearGroup (Fin 2) K)
    (hg : g.1 0 1 ≠ 0 ∨ g.1 1 0 ≠ 0 ∨ g.1 0 0 ≠ g.1 1 1)
    (hh : h.1 0 1 ≠ 0 ∨ h.1 1 0 ≠ 0 ∨ h.1 0 0 ≠ h.1 1 1)
    (ht : Matrix.trace g.1 = Matrix.trace h.1) :
    ∃ (P : Matrix (Fin 2) (Fin 2) K) (hP : IsUnit P.det), conjSL2 P hP h = g := by
  obtain ⟨Pg, hPg, hg'⟩ := exists_cyclic_sl g hg
  obtain ⟨Ph, hPh, hh'⟩ := exists_cyclic_sl h hh
  rw [← ht] at hh'
  have hu : IsUnit (Pg * Ph⁻¹).det := by
    rw [det_mul]; exact hPg.mul (isUnit_nonsing_inv_det _ hPh)
  refine ⟨Pg * Ph⁻¹, hu, ?_⟩
  apply Subtype.ext
  rw [conjSL2_val]
  have h1 : Ph⁻¹ * h.1 = !![0, -1; 1, Matrix.trace g.1] * Ph⁻¹ := by
    calc Ph⁻¹ * h.1 = Ph⁻¹ * (h.1 * Ph) * Ph⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv Ph hPh, Matrix.mul_one]
      _ = _ := by rw [hh', ← Matrix.mul_assoc, nonsing_inv_mul Ph hPh, Matrix.one_mul]
  have hinv := mul_nonsing_inv (Pg * Ph⁻¹) hu
  have key : Pg * Ph⁻¹ * h.1 = g.1 * (Pg * Ph⁻¹) := by
    rw [Matrix.mul_assoc, h1, ← Matrix.mul_assoc, ← hg', Matrix.mul_assoc]
  calc Pg * Ph⁻¹ * h.1 * (Pg * Ph⁻¹)⁻¹ = g.1 * (Pg * Ph⁻¹) * (Pg * Ph⁻¹)⁻¹ := by rw [key]
    _ = g.1 := by rw [Matrix.mul_assoc, hinv, Matrix.mul_one]

lemma mem_commutatorSet_of_nonscalar (a : K) (ha : a ≠ 0) (ha2 : a ^ 2 ≠ 1)
    (g : SpecialLinearGroup (Fin 2) K)
    (hg : g.1 0 1 ≠ 0 ∨ g.1 1 0 ≠ 0 ∨ g.1 0 0 ≠ g.1 1 1) :
    ∃ A B : SpecialLinearGroup (Fin 2) K, A * B * A⁻¹ * B⁻¹ = g := by
  obtain ⟨A, B, h01, htr⟩ := exists_commutator a (Matrix.trace g.1) ha ha2
  obtain ⟨P, hP, hPe⟩ := conj_eq_of_trace g (A * B * A⁻¹ * B⁻¹) hg (Or.inl h01) htr.symm
  refine ⟨conjSL2 P hP A, conjSL2 P hP B, ?_⟩
  rw [← hPe]
  simp [map_mul, map_inv]

end CFSG.LeanEval.Ore
