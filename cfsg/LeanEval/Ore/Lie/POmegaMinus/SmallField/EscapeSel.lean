module

public import LeanEval.Ore.Lie.POmegaMinus.SmallField.EscapeSelAux

/-!
# Escape, selection: choice of the Eichler parameters `(α, x)` over `𝔽₂`

Pure linear algebra on `D : 2×m`, `F : m×m` (the data of `um`), `a, b` (`R - 1 = a bᵀ`):
there is `(α, x)` with `D x = 0` such that either `x ≠ a ∧ τ ∉ {0, b}` or `x = a ∧ τ = b`.
Case split on the rows `d₀, d₁` of `D`: independent; a nonzero row `d ≠ b`; rows in `{0, b}` not both zero
(use `x = a`); `D = 0` (then `F` is alternating and nonzero, take `x ∈ {e_i, e_j, e_i + e_j}`).
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix CFSG.Open

variable {m : ℕ} {K : Type} [Field K]

theorem select_move (hK2 : Nat.card K = 2) (hm : 5 ≤ m)
    (D : Matrix (Fin 2) (Fin m) K) (F : Matrix (Fin m) (Fin m) K) (a b : Fin m → K)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ⬝ᵥ b = 0)
    (h0 : ∀ x : Fin m → K, x ⬝ᵥ (F *ᵥ x) + QA 1 1 (D *ᵥ x) = 0)
    (hsym : F + Fᵀ = Dᵀ * JA (1 : K) 1 * D) (hne : ¬ (D = 0 ∧ F = 0)) :
    ∃ (α : Fin 2 → K) (x : Fin m → K), QA 1 1 α = 1 ∧ x ≠ 0 ∧ D *ᵥ x = 0 ∧
      ((x ≠ a ∧ tauV D F α x ≠ 0 ∧ tauV D F α x ≠ b) ∨ (x = a ∧ tauV D F α x = b)) := by
  classical
  obtain ⟨hc, h2⟩ := sel_char hK2
  have hdd : ∀ c : K, c + c = 0 := fun c => by linear_combination c * h2
  have hvv : ∀ v : Fin m → K, v + v = 0 := fun v => by
    ext i; simp only [Pi.add_apply, Pi.zero_apply]; exact hdd _
  have hJ : ∀ α : Fin 2 → K, tauV D F α = fun x => α 1 • D 0 + α 0 • D 1 + Fᵀ *ᵥ x := by
    intro α; funext x
    ext j
    simp [tauV, JA, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply, h2]
    ring
  have hDx : ∀ x, D *ᵥ x = ![D 0 ⬝ᵥ x, D 1 ⬝ᵥ x] := fun x => by
    ext i; fin_cases i <;> rfl
  have hQ0 : QA (1 : K) 1 ![1, 0] = 1 := by simp [QA]
  have hQ1 : QA (1 : K) 1 ![0, 1] = 1 := by simp [QA]
  have hQ2 : QA (1 : K) 1 ![1, 1] = 1 := by simp [QA]; linear_combination h2
  have hS : ∀ u w : Fin m → K, (u = 0 ∨ u = b) → (w = 0 ∨ w = b) → (u + w = 0 ∨ u + w = b) := by
    intro u w hu hw
    rcases hu with rfl | rfl <;> rcases hw with rfl | rfl <;> simp [hvv]
  by_cases hrows : (D 0 = 0 ∨ D 0 = b) ∧ (D 1 = 0 ∨ D 1 = b)
  swap
  · -- some row outside {0, b}: any `x ∈ ker D ∖ span{a}`
    obtain ⟨x, hx, hx0, hxa⟩ := sel_ker hm D a ha
    have key : ∃ α, QA (1 : K) 1 α = 1 ∧ (α 1 • D 0 + α 0 • D 1 + Fᵀ *ᵥ x ≠ 0 ∧
        α 1 • D 0 + α 0 • D 1 + Fᵀ *ᵥ x ≠ b) := by
      by_contra hh
      push_neg at hh
      have e1 := hh _ hQ0
      have e2 := hh _ hQ1
      have e3 := hh _ hQ2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, zero_smul, add_zero,
        zero_add] at e1 e2 e3
      have m1 : D 1 + Fᵀ *ᵥ x = 0 ∨ D 1 + Fᵀ *ᵥ x = b := by
        by_cases h : D 1 + Fᵀ *ᵥ x = 0
        · exact Or.inl h
        · exact Or.inr (e1 h)
      have m2 : D 0 + Fᵀ *ᵥ x = 0 ∨ D 0 + Fᵀ *ᵥ x = b := by
        by_cases h : D 0 + Fᵀ *ᵥ x = 0
        · exact Or.inl h
        · exact Or.inr (e2 h)
      have m3 : D 0 + D 1 + Fᵀ *ᵥ x = 0 ∨ D 0 + D 1 + Fᵀ *ᵥ x = b := by
        by_cases h : D 0 + D 1 + Fᵀ *ᵥ x = 0
        · exact Or.inl h
        · exact Or.inr (e3 h)
      set v := Fᵀ *ᵥ x
      have p0 : D 0 = 0 ∨ D 0 = b := by
        have := hS _ _ m3 m1
        have eq : D 0 + D 1 + v + (D 1 + v) = D 0 := by
          ext i; simp only [Pi.add_apply]; linear_combination (D 1 i + v i) * h2
        rwa [eq] at this
      have p1 : D 1 = 0 ∨ D 1 = b := by
        have := hS _ _ m3 m2
        have eq : D 0 + D 1 + v + (D 0 + v) = D 1 := by
          ext i; simp only [Pi.add_apply]; linear_combination (D 0 i + v i) * h2
        rwa [eq] at this
      exact hrows ⟨p0, p1⟩
    obtain ⟨α, hα, h1, h2'⟩ := key
    refine ⟨α, x, hα, hx0, hx, Or.inl ⟨hxa, ?_, ?_⟩⟩ <;> rw [hJ]
    · exact h1
    · exact h2'
  · obtain ⟨hp, hq⟩ := hrows
    have hT : ∀ α x, tauV D F α x = α 1 • D 0 + α 0 • D 1 + Fᵀ *ᵥ x := fun α x => by rw [hJ]
    by_cases hD : D 0 = 0 ∧ D 1 = 0
    · have hD' : D = 0 := by
        ext i j; fin_cases i
        · simpa using congrFun hD.1 j
        · simpa using congrFun hD.2 j
      subst hD'
      have hF : F ≠ 0 := fun h => hne ⟨rfl, h⟩
      have hsym' : F + Fᵀ = 0 := by simpa using hsym
      have hFt : Fᵀ = F := by
        ext i j
        have := congrFun (congrFun hsym' i) j
        simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.zero_apply] at this ⊢
        linear_combination this - F i j * h2
      have halt : ∀ x, x ⬝ᵥ (F *ᵥ x) = 0 := fun x => by simpa [QA] using h0 x
      obtain ⟨x, hxa, h1, h2'⟩ := sel_alt hc h2 (by omega) F hFt halt hF a b ha hb
      refine ⟨![1, 0], x, hQ0, ?_, by simp, Or.inl ⟨hxa, ?_, ?_⟩⟩
      · rintro rfl; simp at h1
      · rw [hT, hD.1, hD.2]; simpa using h1
      · rw [hT, hD.1, hD.2]; simpa using h2'
    · have hα : ∃ αb α0 : Fin 2 → K, QA (1 : K) 1 αb = 1 ∧ QA (1 : K) 1 α0 = 1 ∧
          αb 1 • D 0 + αb 0 • D 1 = b ∧ α0 1 • D 0 + α0 0 • D 1 = 0 := by
        rcases hp with h0' | h0' <;> rcases hq with h1' | h1'
        · exact absurd ⟨h0', h1'⟩ hD
        · exact ⟨![1, 0], ![0, 1], hQ0, hQ1, by simp [h0', h1'], by simp [h0', h1']⟩
        · exact ⟨![0, 1], ![1, 0], hQ1, hQ0, by simp [h0', h1'], by simp [h0', h1']⟩
        · exact ⟨![0, 1], ![1, 1], hQ1, hQ2, by simp [h0', h1'], by simp [h0', h1', hvv]⟩
      obtain ⟨αb, α0, hQb, hQ0', htb, ht0⟩ := hα
      have hrow : ∀ r : Fin m → K, (r = 0 ∨ r = b) → ∀ x, x ⬝ᵥ b = 0 → r ⬝ᵥ x = 0 := by
        rintro r (rfl | rfl) x hx
        · simp
        · rw [dotProduct_comm]; exact hx
      have hker : ∀ x, x ⬝ᵥ b = 0 → D *ᵥ x = 0 := fun x hx => by
        rw [hDx]; ext i; fin_cases i
        · exact hrow _ hp x hx
        · exact hrow _ hq x hx
      have hba : a ⬝ᵥ b = 0 := hab
      rcases sel_W hc h2 (by omega) (fun x => Fᵀ *ᵥ x) (fun x y => Matrix.mulVec_add _ _ _) a b hb
        hba with h | h | ⟨x, hxb, hxa, h1, h2'⟩
      · refine ⟨αb, a, hQb, ha, hker a hba, Or.inr ⟨rfl, ?_⟩⟩
        rw [hT, htb]; rw [h, add_zero]
      · refine ⟨α0, a, hQ0', ha, hker a hba, Or.inr ⟨rfl, ?_⟩⟩
        rw [hT, ht0]; rw [h, zero_add]
      · refine ⟨α0, x, hQ0', ?_, hker x hxb, Or.inl ⟨hxa, ?_, ?_⟩⟩
        · rintro rfl; simp at h1
        · rw [hT, ht0, zero_add]; exact h1
        · rw [hT, ht0, zero_add]; exact h2'

end CFSG.LeanEval.Ore.OmegaMinus
