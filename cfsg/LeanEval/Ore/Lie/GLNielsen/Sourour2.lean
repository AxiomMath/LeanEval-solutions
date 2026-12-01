module

public import LeanEval.Ore.Lie.PSU.Small2.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases

/-!
# N4 (part): the `2 × 2` choice of `S`
-/

public section

namespace CFSG.LeanEval.Ore.GLNielsen

open Polynomial Matrix CFSG.LeanEval.Ore.SUn.Small2

variable {K : Type*} [Field K]

lemma exists_sq_ne (hK : 4 ≤ Nat.card K) (κ : K) : ∃ x : K, x ≠ 0 ∧ x ^ 2 ≠ κ := by
  by_contra hcon
  classical
  push Not at hcon
  haveI : Finite K := Nat.finite_of_card_ne_zero (by omega)
  haveI := Fintype.ofFinite K
  have h1 : κ = 1 := by simpa using (hcon 1 one_ne_zero).symm
  have hsub : (Finset.univ : Finset K) ⊆ {0, 1, -1} := by
    intro x _
    by_cases hx : x = 0
    · simp [hx]
    · have := hcon x hx
      rw [h1] at this
      have h : (x - 1) * (x + 1) = 0 := by linear_combination this
      rcases mul_eq_zero.1 h with h | h
      · simp [sub_eq_zero.1 h]
      · simp [eq_neg_of_add_eq_zero_left h]
  have := Finset.card_le_card hsub
  have h3 : ({0, 1, -1} : Finset K).card ≤ 3 := Finset.card_le_three
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at this
  omega

lemma charpoly_conj' (W N : Matrix (Fin 2) (Fin 2) K) (hW : IsUnit W.det) :
    (W * N * W⁻¹).charpoly = N.charpoly := by
  rw [Matrix.mul_assoc, Matrix.charpoly_mul_comm, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hW,
    Matrix.mul_one]

lemma det_conj' (W N : Matrix (Fin 2) (Fin 2) K) (hW : IsUnit W.det) :
    (W * N * W⁻¹).det = N.det := by
  rw [Matrix.mul_assoc, Matrix.det_mul_comm, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hW,
    Matrix.mul_one]

lemma two_charpoly (N : Matrix (Fin 2) (Fin 2) K) (t₁ t₂ : K) (h1 : N.trace = t₁ + t₂)
    (h2 : N.det = t₁ * t₂) : N.charpoly = (X - Polynomial.C t₁) * (X - Polynomial.C t₂) := by
  rw [Matrix.charpoly_fin_two, h1, h2]
  simp only [Polynomial.C_add, Polynomial.C_mul]
  ring

lemma two_neg_charpoly (N : Matrix (Fin 2) (Fin 2) K) (t₁ t₂ : K) (h1 : N.trace = -(t₁ + t₂))
    (h2 : N.det = t₁ * t₂) : (-N).charpoly = (X - Polynomial.C t₁) * (X - Polynomial.C t₂) := by
  apply two_charpoly
  · simp [h1]
  · simp [Matrix.det_neg, h2]

lemma reduce {δ : K} {A W A₀ S₀ : Matrix (Fin 2) (Fin 2) K} (hW : IsUnit W.det)
    (hAW : A * W = W * A₀) (hS : S₀.det = δ) (hδ : δ ≠ 0)
    (hnp : ∃ s₁ s₂ : K, s₁ ≠ s₂ ∧ S₀.charpoly = (X - Polynomial.C s₁) * (X - Polynomial.C s₂))
    (ht : ∃ t₁ t₂ : K, t₁ ≠ t₂ ∧
      (-(S₀⁻¹ * A₀)).charpoly = (X - Polynomial.C t₁) * (X - Polynomial.C t₂)) :
    ∃ S : Matrix (Fin 2) (Fin 2) K, S.det = δ ∧ NonPrimary S ∧
      ∃ t₁ t₂ : K, t₁ ≠ t₂ ∧
        (-(S⁻¹ * A)).charpoly = (X - Polynomial.C t₁) * (X - Polynomial.C t₂) := by
  refine ⟨W * S₀ * W⁻¹, by rw [det_conj' _ _ hW, hS], ?_, ?_⟩
  · obtain ⟨s₁, s₂, hne, hc⟩ := hnp
    refine ⟨X - Polynomial.C s₁, X - Polynomial.C s₂,
      Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 hne).isUnit, ?_, ?_, ?_⟩
    · simp
    · simp
    · rw [charpoly_conj' _ _ hW, hc]
  · obtain ⟨t₁, t₂, hne, hc⟩ := ht
    refine ⟨t₁, t₂, hne, ?_⟩
    have hA : A = W * A₀ * W⁻¹ := by
      rw [← hAW, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hW, Matrix.mul_one]
    have hinv : (W * S₀ * W⁻¹)⁻¹ = W * S₀⁻¹ * W⁻¹ := by
      rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hW,
        Matrix.mul_assoc]
    have key : (W * S₀ * W⁻¹)⁻¹ * A = W * (S₀⁻¹ * A₀) * W⁻¹ := by
      rw [hinv, hA]
      have : W⁻¹ * (W * A₀) = A₀ := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hW, Matrix.one_mul]
      calc W * S₀⁻¹ * W⁻¹ * (W * A₀ * W⁻¹)
          = W * S₀⁻¹ * (W⁻¹ * (W * A₀)) * W⁻¹ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [this, Matrix.mul_assoc W]
    have : -((W * S₀ * W⁻¹)⁻¹ * A) = W * (-(S₀⁻¹ * A₀)) * W⁻¹ := by
      rw [key]; simp [Matrix.mul_neg, Matrix.neg_mul]
    rw [this, charpoly_conj' _ _ hW, hc]

/-- companion matrix computation -/
lemma comp_entries {δ s₁ s₂ : K} (hδ : δ ≠ 0) (hs : s₁ * s₂ = δ) (p q r u : K) :
    ((!![0, 1; -δ, s₁ + s₂] : Matrix (Fin 2) (Fin 2) K)⁻¹ * !![p, q; r, u]) =
      !![(s₁ + s₂) / δ * p - r / δ, (s₁ + s₂) / δ * q - u / δ; p, q] := by
  have : (!![0, 1; -δ, s₁ + s₂] : Matrix (Fin 2) (Fin 2) K)⁻¹ = !![(s₁ + s₂) / δ, -1 / δ; 1, 0] := by
    apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring
  rw [this]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma comp_charpoly {δ s₁ s₂ : K} (hδ : δ ≠ 0) (hs : s₁ * s₂ = δ) (hne : s₁ ≠ s₂) :
    (!![0, 1; -δ, s₁ + s₂] : Matrix (Fin 2) (Fin 2) K).det = δ ∧
    ∃ s₁' s₂' : K, s₁' ≠ s₂' ∧ (!![0, 1; -δ, s₁ + s₂] : Matrix (Fin 2) (Fin 2) K).charpoly =
      (X - Polynomial.C s₁') * (X - Polynomial.C s₂') := by
  refine ⟨by simp [Matrix.det_fin_two], s₁, s₂, hne, two_charpoly _ _ _ ?_ ?_⟩
  · simp [Matrix.trace_fin_two]
  · simp [Matrix.det_fin_two, hs]


/-- For `C ∈ GL₂(K)`, `|K| ≥ 4`, `δ ≠ 0`: there is `S` with `det S = δ`, `S` nonprimary (two distinct
eigenvalues in `K`) and `-(S⁻¹ * C)` having charpoly `(X - t₁)(X - t₂)` with `t₁ ≠ t₂` in `K`.
Sketch: `charpoly (S⁻¹ C) = charpoly (C S⁻¹)` (`Matrix.charpoly_mul_comm`).  If `C = c•1`: `S = diag(s₁,s₂)`,
`s₁s₂ = δ`, `s₁ ≠ s₂` (choose `s₂ ∈ Kˣ` with `s₂² ≠ δ`; `|Kˣ| ≥ 3`).  Otherwise pick `v` with `v, Cv`
independent, `W = [v | ρ C v]`, `W⁻¹ C W = [[0,-ρ d],[ρ⁻¹, τ]]` (`d = det C`, `τ = tr C`, Cayley–Hamilton);
for the companion-type `C₀` take `S₀ = [[0,1],[-δ,e]]` (`e = s₁+s₂`, `s₁s₂ = δ`, `s₁ ≠ s₂`), then
`C₀ S₀⁻¹` is lower triangular with diagonal `(ρ d, 1/(ρ δ))`, distinct iff `ρ² d δ ≠ 1` (choose `ρ`); finally
`S = W S₀ W⁻¹`. -/
theorem exists_S2 (hK : 4 ≤ Nat.card K) {δ : K} (hδ : δ ≠ 0) {A : Matrix (Fin 2) (Fin 2) K}
    (hA : IsUnit A.det) :
    ∃ S : Matrix (Fin 2) (Fin 2) K, S.det = δ ∧ NonPrimary S ∧
      ∃ t₁ t₂ : K, t₁ ≠ t₂ ∧
        (-(S⁻¹ * A)).charpoly = (X - Polynomial.C t₁) * (X - Polynomial.C t₂) := by
  obtain ⟨a, b, c, f, rfl⟩ : ∃ a b c f : K, A = !![a, b; c, f] :=
    ⟨_, _, _, _, Matrix.eta_fin_two A⟩
  have hd : a * f - b * c ≠ 0 := by
    simpa [Matrix.det_fin_two, isUnit_iff_ne_zero] using hA
  obtain ⟨s₂, hs₂0, hs₂⟩ := exists_sq_ne hK δ
  have hs : δ / s₂ * s₂ = δ := by field_simp
  have hne : δ / s₂ ≠ s₂ := by
    intro h; apply hs₂
    have h' : δ = s₂ * s₂ := by rwa [div_eq_iff hs₂0] at h
    rw [sq]; exact h'.symm
  obtain ⟨hdet, hnp⟩ := comp_charpoly hδ hs hne
  by_cases hsc : b = 0 ∧ c = 0 ∧ f = a
  · obtain ⟨rfl, rfl, rfl⟩ := hsc
    have ha : f ≠ 0 := by intro h; apply hd; simp [h]
    refine reduce (W := 1) (A₀ := !![f, 0; 0, f]) (S₀ := !![0, 1; -δ, δ / s₂ + s₂])
      (by simp) (by simp) hdet hδ hnp ⟨-f / (δ / s₂), -f / s₂, ?_, ?_⟩
    · intro h
      apply hne
      have : f / (δ / s₂) = f / s₂ := by simpa [neg_div] using h
      field_simp at this ⊢
      simpa [ha] using this.symm
    · rw [comp_entries hδ hs]
      apply two_neg_charpoly
      · simp [Matrix.trace_fin_two]; field_simp
      · simp [Matrix.det_fin_two]; field_simp
  · -- nonscalar
    have hex : ∃ v₀ v₁ : K, v₀ * (c * v₀ + f * v₁) - v₁ * (a * v₀ + b * v₁) ≠ 0 := by
      by_contra hcon
      push Not at hcon
      apply hsc
      have h1 := hcon 1 0
      have h2 := hcon 0 1
      have h3 := hcon 1 1
      exact ⟨by linear_combination (-1 : K) * h2, by linear_combination h1,
        by linear_combination h3 - h1 - h2⟩
    obtain ⟨v₀, v₁, hD⟩ := hex
    obtain ⟨ρ, hρ0, hρ⟩ := exists_sq_ne hK (1 / ((a * f - b * c) * δ))
    have hρ' : ρ ^ 2 * ((a * f - b * c) * δ) ≠ 1 := by
      intro h; exact hρ (by rw [eq_div_iff (mul_ne_zero hd hδ)]; exact h)
    have hWdet : (!![v₀, ρ * (a * v₀ + b * v₁); v₁, ρ * (c * v₀ + f * v₁)] :
        Matrix (Fin 2) (Fin 2) K).det ≠ 0 := by
      rw [Matrix.det_fin_two_of]
      intro h; apply mul_ne_zero hρ0 hD; linear_combination h
    refine reduce (W := !![v₀, ρ * (a * v₀ + b * v₁); v₁, ρ * (c * v₀ + f * v₁)])
      (A₀ := !![0, -ρ * (a * f - b * c); ρ⁻¹, a + f]) (S₀ := !![0, 1; -δ, δ / s₂ + s₂])
      (isUnit_iff_ne_zero.2 hWdet) ?_ hdet hδ hnp
      ⟨ρ * (a * f - b * c), 1 / (δ * ρ), ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring
    · intro h
      apply hρ'
      field_simp at h
      linear_combination h
    · rw [comp_entries hδ hs]
      apply two_neg_charpoly
      · simp [Matrix.trace_fin_two]; field_simp
      · simp [Matrix.det_fin_two]; field_simp

end CFSG.LeanEval.Ore.GLNielsen
