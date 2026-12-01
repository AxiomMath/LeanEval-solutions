module

public import LeanEval.Ore.Lie.PSU.Three.Decomp

/-!
# PSU_3: reduction

Conjugating an element of `SU_3(q)` to move an entry off the bad locus: `reduce_outside`, `exists_conj_moves`, `tri_of_SU`.
-/

public section

namespace CFSG.LeanEval.Ore.SU3

open Matrix

variable {K : Type} [Field K] {σ : K →+* K} (hσσ : ∀ x, σ (σ x) = x)

include hσσ in
theorem uG_inv {a b : K} (h : Valid σ a b) : (uG σ a b)⁻¹ = uG σ (-a) (σ b) := by
  exact inv_eq_of_mul_eq_one_right (uG_mul_neg hσσ h)

include hσσ in
/-- the bottom-right entry of `x⁻¹ g x` -/
theorem conj_entry {a b : K} (h : Valid σ a b) (g : GL (Fin 3) K) :
    (((uG σ a b)⁻¹ * g * uG σ a b : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) 2 2 =
      (g : Matrix (Fin 3) (Fin 3) K) 2 0 * b - (g : Matrix (Fin 3) (Fin 3) K) 2 1 * σ a +
        (g : Matrix (Fin 3) (Fin 3) K) 2 2 := by
  rw [uG_inv hσσ h]
  change (uM σ (-a) (σ b) * (g : Matrix (Fin 3) (Fin 3) K) * uM σ a b) 2 2 = _
  simp [uM, Matrix.mul_apply, Fin.sum_univ_three, Matrix.vecMul, dotProduct]
  ring

include hσσ in
theorem reduce_outside (hN : ∀ s : K, σ s = s → ∃ a, a * σ a = s) {g : GL (Fin 3) K}
    (hg : (g : Matrix (Fin 3) (Fin 3) K) 2 0 ≠ 0) :
    ∃ x ∈ Qsub σ hσσ, (((x⁻¹ * g * x : GL (Fin 3) K)) : Matrix (Fin 3) (Fin 3) K) 2 2 = 1 := by
  set g20 := (g : Matrix (Fin 3) (Fin 3) K) 2 0
  set g21 := (g : Matrix (Fin 3) (Fin 3) K) 2 1
  set g22 := (g : Matrix (Fin 3) (Fin 3) K) 2 2
  set α := (1 - g22) / g20 with hα
  set β := g21 / g20 with hβ
  have hρ : σ (β * σ β - (α + σ α)) = β * σ β - (α + σ α) := by
    simp only [map_sub, map_mul, map_add, hσσ]; ring
  obtain ⟨a0, ha0⟩ := hN _ hρ
  set a := a0 - β with ha
  set b := α + β * σ a with hb
  have hv : Valid σ a b := by
    show _ + σ _ + _ = 0
    simp only [hb, ha, map_add, map_mul, map_sub, hσσ]
    linear_combination ha0
  refine ⟨uG σ a b, uG_mem_Q hσσ hv, ?_⟩
  rw [conj_entry hσσ hv]
  have : g20 * β = g21 := by rw [hβ]; field_simp
  have h2 : g20 * α = 1 - g22 := by rw [hα]; field_simp
  rw [hb]
  linear_combination h2 + σ a * this

include hσσ in
theorem conj_entry02 {a b : K} (h : Valid σ a b) (g : GL (Fin 3) K)
    (h10 : (g : Matrix (Fin 3) (Fin 3) K) 1 0 = 0) (h20 : (g : Matrix (Fin 3) (Fin 3) K) 2 0 = 0)
    (h21 : (g : Matrix (Fin 3) (Fin 3) K) 2 1 = 0) :
    (((uG σ a b) * g * (uG σ a b)⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) 0 2 =
      (g : Matrix (Fin 3) (Fin 3) K) 0 0 * σ b + (g : Matrix (Fin 3) (Fin 3) K) 0 1 * σ a +
        (g : Matrix (Fin 3) (Fin 3) K) 0 2 +
        a * ((g : Matrix (Fin 3) (Fin 3) K) 1 1 * σ a + (g : Matrix (Fin 3) (Fin 3) K) 1 2) +
        b * (g : Matrix (Fin 3) (Fin 3) K) 2 2 := by
  rw [uG_inv hσσ h]
  change (uM σ a b * (g : Matrix (Fin 3) (Fin 3) K) * uM σ (-a) (σ b)) 0 2 = _
  simp [uM, Matrix.mul_apply, Fin.sum_univ_three, Matrix.vecMul, dotProduct, h10, h20, h21]
  ring

include hσσ in
theorem tri_of_SU {g : GL (Fin 3) K} (hg : g ∈ SU σ (Jm : Matrix (Fin 3) (Fin 3) K))
    (h20 : (g : Matrix (Fin 3) (Fin 3) K) 2 0 = 0) :
    (g : Matrix (Fin 3) (Fin 3) K) 2 1 = 0 ∧ (g : Matrix (Fin 3) (Fin 3) K) 1 0 = 0 := by
  have hr := row_id hg
  have e22 := congrFun (congrFun hr 2) 2
  simp [Matrix.mul_apply, Fin.sum_univ_three, adj, Jm, h20] at e22
  have hc := congrFun (congrFun hg.1 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_three, adj, Jm, h20] at hc
  exact ⟨e22, hc⟩

include hσσ in
theorem exists_conj_moves (hT : ∀ s : K, σ s = s → ∃ b, b + σ b = s)
    (hk : ∃ k : K, k ≠ 0 ∧ k + σ k = 0)
    (hP : ∀ α β γ : K, (∀ a : K, α * (a * σ a) + β * σ a + γ * a = 0) → α = 0 ∧ β = 0 ∧ γ = 0)
    {g : GL (Fin 3) K} (hg : g ∈ SU σ (Jm : Matrix (Fin 3) (Fin 3) K))
    (h20 : (g : Matrix (Fin 3) (Fin 3) K) 2 0 = 0)
    (hns : ¬ ∃ s : K, (g : Matrix (Fin 3) (Fin 3) K) = s • (1 : Matrix (Fin 3) (Fin 3) K)) :
    ∃ x ∈ Qsub σ hσσ, (((x * g * x⁻¹ : GL (Fin 3) K)) : Matrix (Fin 3) (Fin 3) K) 0 2 ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h21, h10⟩ := tri_of_SU hσσ hg h20
  have H : ∀ a b, Valid σ a b → (g : Matrix (Fin 3) (Fin 3) K) 0 0 * σ b +
      (g : Matrix (Fin 3) (Fin 3) K) 0 1 * σ a + (g : Matrix (Fin 3) (Fin 3) K) 0 2 +
      a * ((g : Matrix (Fin 3) (Fin 3) K) 1 1 * σ a + (g : Matrix (Fin 3) (Fin 3) K) 1 2) +
      b * (g : Matrix (Fin 3) (Fin 3) K) 2 2 = 0 := by
    intro a b hv
    rw [← conj_entry02 hσσ hv g h10 h20 h21]
    exact hcon _ (uG_mem_Q hσσ hv)
  have g02 : (g : Matrix (Fin 3) (Fin 3) K) 0 2 = 0 := by
    have := H 0 0 (by simp [Valid])
    simpa using this
  obtain ⟨k, hk0, hkk⟩ := hk
  have g22 : (g : Matrix (Fin 3) (Fin 3) K) 2 2 = (g : Matrix (Fin 3) (Fin 3) K) 0 0 := by
    have := H 0 k (by simp [Valid, hkk])
    have hσk : σ k = -k := by linear_combination hkk
    simp [hσk, g02] at this
    have : ((g : Matrix (Fin 3) (Fin 3) K) 2 2 - (g : Matrix (Fin 3) (Fin 3) K) 0 0) * k = 0 := by
      linear_combination this
    rcases mul_eq_zero.1 this with h | h
    · linear_combination h
    · exact absurd h hk0
  have hall : ∀ a : K, ((g : Matrix (Fin 3) (Fin 3) K) 1 1 - (g : Matrix (Fin 3) (Fin 3) K) 0 0) *
      (a * σ a) + (g : Matrix (Fin 3) (Fin 3) K) 0 1 * σ a +
      (g : Matrix (Fin 3) (Fin 3) K) 1 2 * a = 0 := by
    intro a
    obtain ⟨b, hb⟩ := hT (-(a * σ a)) (by simp [hσσ]; ring)
    have hv : Valid σ a b := by
      show _ + σ _ + _ = 0
      linear_combination hb
    have := H a b hv
    rw [g02, g22] at this
    linear_combination this - (g : Matrix (Fin 3) (Fin 3) K) 0 0 * hb
  obtain ⟨c1, c2, c3⟩ := hP _ _ _ hall
  apply hns
  refine ⟨(g : Matrix (Fin 3) (Fin 3) K) 0 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [g02, g22, h20, h21, h10] <;>
    first | done | linear_combination c1 | linear_combination c2 | linear_combination c3

end CFSG.LeanEval.Ore.SU3
