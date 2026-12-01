module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

public section

namespace CFSG.LeanEval.Ore

open Matrix

variable {K : Type} [Field K]

open scoped Classical in
theorem card_ker_functional_le [Fintype K] (r : Fin 2 → K) (hr : r ≠ 0) :
    (Finset.univ.filter (fun y : Fin 2 → K => r ⬝ᵥ y = 0)).card ≤ Fintype.card K := by
  have hex : r 0 ≠ 0 ∨ r 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hr
    ext i; fin_cases i <;> simp [h.1, h.2]
  rcases hex with h0 | h1
  · calc _ ≤ (Finset.univ : Finset K).card := by
          refine Finset.card_le_card_of_injOn (fun y : Fin 2 → K => y 1) (fun _ _ => Finset.mem_univ _) ?_
          intro y hy y' hy' he
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq,
            dotProduct, Fin.sum_univ_two] at hy hy' he
          ext i; fin_cases i
          · simp only [Fin.zero_eta]
            have : r 0 * (y 0 - y' 0) = 0 := by
              have : y 1 = y' 1 := he
              linear_combination hy - hy' - r 1 * this
            rcases mul_eq_zero.mp this with h | h
            · exact absurd h h0
            · linear_combination h
          · exact he
      _ = _ := Finset.card_univ
  · calc _ ≤ (Finset.univ : Finset K).card := by
          refine Finset.card_le_card_of_injOn (fun y : Fin 2 → K => y 0) (fun _ _ => Finset.mem_univ _) ?_
          intro y hy y' hy' he
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq,
            dotProduct, Fin.sum_univ_two] at hy hy' he
          ext i; fin_cases i
          · exact he
          · simp only [Fin.mk_one]
            have : r 1 * (y 1 - y' 1) = 0 := by
              have : y 0 = y' 0 := he
              linear_combination hy - hy' - r 0 * this
            rcases mul_eq_zero.mp this with h | h
            · exact absurd h h1
            · linear_combination h
      _ = _ := Finset.card_univ

open scoped Classical in
theorem exists_good_vec [Fintype K] (hq : 4 ≤ Fintype.card K) (R : Finset (Fin 2 → K))
    (hR0 : ∀ r ∈ R, r ≠ 0) (hRc : R.card ≤ 4) :
    ∃ y : Fin 2 → K, y ≠ 0 ∧ ∀ r ∈ R, r ⬝ᵥ y ≠ 0 := by
  classical
  by_contra hcon
  push Not at hcon
  have hsub : (Finset.univ.erase (0 : Fin 2 → K)) ⊆
      R.biUnion (fun r => (Finset.univ.filter (fun y : Fin 2 → K => r ⬝ᵥ y = 0)).erase 0) := by
    intro y hy
    obtain ⟨hy0, -⟩ := Finset.mem_erase.mp hy
    obtain ⟨r, hr, hry⟩ := hcon y hy0
    exact Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_erase.mpr ⟨hy0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hry⟩⟩⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_biUnion_le (s := R)
    (t := fun r => (Finset.univ.filter (fun y : Fin 2 → K => r ⬝ᵥ y = 0)).erase 0)
  have h3 : ∀ r ∈ R, ((Finset.univ.filter (fun y : Fin 2 → K => r ⬝ᵥ y = 0)).erase 0).card
      ≤ Fintype.card K - 1 := by
    intro r hr
    rw [Finset.card_erase_of_mem (by simp)]
    exact Nat.sub_le_sub_right (card_ker_functional_le r (hR0 r hr)) 1
  have h4 : (R.biUnion fun r => ((Finset.univ.filter (fun y : Fin 2 → K => r ⬝ᵥ y = 0)).erase 0)).card
      ≤ 4 * (Fintype.card K - 1) := by
    refine h2.trans ?_
    calc _ ≤ ∑ _r ∈ R, (Fintype.card K - 1) := Finset.sum_le_sum h3
      _ = R.card * (Fintype.card K - 1) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hRc
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin] at h1
  obtain ⟨q, hqq⟩ : ∃ q, Fintype.card K = q + 4 := ⟨Fintype.card K - 4, by omega⟩
  rw [hqq] at h1 h4
  have : (q + 4) ^ 2 - 1 ≤ 4 * (q + 4 - 1) := h1.trans h4
  have h5 : 1 ≤ (q + 4) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h6 : q + 4 - 1 = q + 3 := by omega
  rw [h6] at this
  zify [h5] at this
  nlinarith [sq_nonneg (q : ℤ)]

theorem det_sub_one_ne_of_rank (A : Matrix (Fin 2) (Fin 2) K) (hrk : 2 ≤ (A - 1).rank) :
    (A - 1).det ≠ 0 := by
  intro h0
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  have hker : 0 < Module.finrank K (LinearMap.ker (A - 1).mulVecLin) := by
    apply Module.finrank_pos_iff_exists_ne_zero.mpr
    exact ⟨⟨v, LinearMap.mem_ker.mpr hv⟩, fun h => hv0 (congrArg Subtype.val h)⟩
  have := LinearMap.finrank_range_add_finrank_ker (A - 1).mulVecLin
  rw [Module.finrank_fin_fun] at this
  have hr : (A - 1).rank = Module.finrank K (LinearMap.range (A - 1).mulVecLin) := rfl
  omega

theorem exists_eig_row (A : Matrix (Fin 2) (Fin 2) K) (hns : ∀ c : K, A ≠ c • 1) (l : K) :
    ∃ r : Fin 2 → K, r ≠ 0 ∧ ∀ y, A *ᵥ y = l • y → r ⬝ᵥ y = 0 := by
  have hM : A - l • 1 ≠ 0 := fun h => hns l (sub_eq_zero.mp h)
  obtain ⟨i, j, hij⟩ : ∃ i j, (A - l • 1) i j ≠ 0 := by
    by_contra h
    push Not at h
    exact hM (by ext i j; simpa using h i j)
  refine ⟨(A - l • 1) i, fun h => hij (by simpa using congrFun h j), fun y hy => ?_⟩
  have : (A - l • 1) *ᵥ y = 0 := by
    rw [sub_mulVec, hy, Matrix.smul_mulVec, Matrix.one_mulVec, sub_self]
  simpa [Matrix.mulVec] using congrFun this i

theorem eig_of_dep (a b c d y0 y1 : K) (hdet : a * d - b * c = 1) (hy : y0 ≠ 0 ∨ y1 ≠ 0)
    (hD : y0 * (c * y0 + d * y1) - y1 * (a * y0 + b * y1) = 0) :
    ∃ l : K, a * y0 + b * y1 = l * y0 ∧ c * y0 + d * y1 = l * y1 ∧
      l ^ 2 - (a + d) * l + 1 = 0 := by
  rcases hy with h0 | h1
  · set l := (a * y0 + b * y1) / y0 with hl
    have e0 : a * y0 + b * y1 = l * y0 := by rw [hl]; field_simp
    have e1 : c * y0 + d * y1 = l * y1 := by
      have : y0 * (c * y0 + d * y1 - l * y1) = 0 := by linear_combination hD + y1 * e0
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h h0
      · linear_combination h
    refine ⟨l, e0, e1, ?_⟩
    have : (l ^ 2 - (a + d) * l + 1) * y0 = 0 := by
      linear_combination (-(l + a - (a + d))) * e0 + (-b) * e1 - y0 * hdet
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h h0
  · set l := (c * y0 + d * y1) / y1 with hl
    have e1 : c * y0 + d * y1 = l * y1 := by rw [hl]; field_simp
    have e0 : a * y0 + b * y1 = l * y0 := by
      have : y1 * (a * y0 + b * y1 - l * y0) = 0 := by linear_combination -hD + y0 * e1
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h h1
      · linear_combination h
    refine ⟨l, e0, e1, ?_⟩
    have : (l ^ 2 - (a + d) * l + 1) * y1 = 0 := by
      linear_combination (-(l + d - (a + d))) * e1 + (-c) * e0 - y1 * hdet
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h h1

end CFSG.LeanEval.Ore
