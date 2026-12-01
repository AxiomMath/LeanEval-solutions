module

public import LeanEval.Ore.Lie.PSU.RankGauss.Defs

/-!
# Det-flip algebra for the Siegel cell of `SU₆`

For a nonzero Hermitian `S : Matrix (Fin 3) (Fin 3) K` (w.r.t. an involution `σ`) and any `λ` in the
fixed field there is a Hermitian `T` with `det (1 + T S) = λ`.
-/

public section

namespace CFSG.LeanEval.Ore.SUn

open Matrix

variable {K : Type} [Field K] (σ : K →+* K)

theorem adjN_apply {n : ℕ} (S : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    adjN σ S i j = σ (S j i) := by
  simp [adjN]

/-- Diagonal case. -/
theorem exists_herm_det_diag (hσσ : ∀ x, σ (σ x) = x) {S : Matrix (Fin 3) (Fin 3) K}
    (hS : adjN σ S = S) {i : Fin 3} (hi : S i i ≠ 0) {l : K} (hl : σ l = l) :
    ∃ T : Matrix (Fin 3) (Fin 3) K, adjN σ T = T ∧ (1 + T * S).det = l := by
  have hSii : σ (S i i) = S i i := by
    have := congrFun (congrFun hS i) i
    rwa [adjN_apply] at this
  set t : K := (l - 1) * (S i i)⁻¹ with ht
  have hσt : σ t = t := by rw [ht, map_mul, map_sub, hl, map_one, map_inv₀, hSii]
  refine ⟨Matrix.of fun r c => if r = i ∧ c = i then t else 0, ?_, ?_⟩
  · ext r c
    rw [adjN_apply]
    by_cases h : r = i ∧ c = i
    · simp [h, hσt]
    · have h' : ¬ (c = i ∧ r = i) := fun h2 => h ⟨h2.2, h2.1⟩
      simp [h, h']
  · fin_cases i <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi ⊢
      simp [Matrix.det_fin_three, Matrix.mul_apply, Fin.sum_univ_three, ht]
      field_simp
      ring

/-- Off-diagonal case: `S i i = S j j = 0`, `S i j ≠ 0`, using norm surjectivity. -/
theorem exists_herm_det_off (hσσ : ∀ x, σ (σ x) = x) (hN : ∀ s : K, σ s = s → ∃ a, a * σ a = s)
    {S : Matrix (Fin 3) (Fin 3) K} (hS : adjN σ S = S) {i j : Fin 3} (hij : i ≠ j)
    (hii : S i i = 0) (hjj : S j j = 0) (ha : S i j ≠ 0) {l : K} (hl : σ l = l) :
    ∃ T : Matrix (Fin 3) (Fin 3) K, adjN σ T = T ∧ (1 + T * S).det = l := by
  have hji : S j i = σ (S i j) := by
    have := congrFun (congrFun hS i) j
    rw [adjN_apply] at this
    rw [← this, hσσ]
  obtain ⟨u, hu⟩ := hN l hl
  set a := S i j with hadef
  have hσa : σ a ≠ 0 := fun h => ha (by simpa [hσσ] using congrArg σ h)
  set t : K := (u - 1) * (σ a)⁻¹ with ht
  have hσt : σ t = (σ u - 1) * a⁻¹ := by
    rw [ht, map_mul, map_sub, map_one, map_inv₀, hσσ]
  refine ⟨Matrix.of fun r c => if r = i ∧ c = j then t else if r = j ∧ c = i then σ t else 0, ?_, ?_⟩
  · ext r c
    rw [adjN_apply]
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (fin_cases r <;> fin_cases c <;> simp [hσσ])
  · fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | skip
    all_goals
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hii hjj ha hji hadef
      simp [Matrix.det_fin_three, Matrix.mul_apply, Fin.sum_univ_three, hii, hjj, hji, ht, hσt, ← hadef]
      simp only [hσσ]
      field_simp
      linear_combination hu

/-- **Det-flip algebra.** For nonzero Hermitian `S` and `l` in the fixed field there is a
Hermitian `T` with `det (1 + T S) = l`. -/
theorem exists_herm_det (hσσ : ∀ x, σ (σ x) = x) (hN : ∀ s : K, σ s = s → ∃ a, a * σ a = s)
    {S : Matrix (Fin 3) (Fin 3) K} (hS : adjN σ S = S) (hS0 : S ≠ 0) {l : K} (hl : σ l = l) :
    ∃ T : Matrix (Fin 3) (Fin 3) K, adjN σ T = T ∧ (1 + T * S).det = l := by
  by_cases hd : ∃ i, S i i ≠ 0
  · obtain ⟨i, hi⟩ := hd
    exact exists_herm_det_diag σ hσσ hS hi hl
  · push Not at hd
    obtain ⟨i, j, hij⟩ : ∃ i j, S i j ≠ 0 := by
      by_contra h
      push Not at h
      exact hS0 (by ext i j; exact h i j)
    have hne : i ≠ j := by
      rintro rfl
      exact hij (hd i)
    exact exists_herm_det_off σ hσσ hN hS hne (hd i) (hd j) hij hl

/-- Second flip, diagonal case: `det (1 + T S) = 1` with `1 + T S` non-scalar. -/
theorem exists_herm_one_diag (hσσ : ∀ x, σ (σ x) = x) {S : Matrix (Fin 3) (Fin 3) K}
    (hS : adjN σ S = S) {i k : Fin 3} (hik : i ≠ k) (hi : S i i ≠ 0) :
    ∃ T : Matrix (Fin 3) (Fin 3) K, adjN σ T = T ∧ (1 + T * S).det = 1 ∧
      ∀ μ : K, 1 + T * S ≠ μ • (1 : Matrix (Fin 3) (Fin 3) K) := by
  have hsym : ∀ r c, σ (S c r) = S r c := fun r c => by
    have := congrFun (congrFun hS r) c
    rwa [adjN_apply] at this
  have hSii : σ (S i i) = S i i := hsym i i
  have hSkk : σ (S k k) = S k k := hsym k k
  have hki : S k i = σ (S i k) := by rw [← hsym i k, hσσ]
  set t : K := (1 - (1 + S k i) * (1 + S i k) + S i i * S k k) * (S i i)⁻¹ with ht
  have hσt : σ t = t := by
    simp only [ht, map_mul, map_add, map_sub, map_one, map_inv₀, hSii, hSkk, hsym i k, hsym k i]
    ring
  refine ⟨Matrix.of fun r c => if r = i ∧ c = i then t else if (r = i ∧ c = k) ∨ (r = k ∧ c = i)
    then 1 else 0, ?_, ?_, ?_⟩
  · ext r c
    rw [adjN_apply]
    fin_cases i <;> fin_cases k <;> first | exact absurd rfl hik | (fin_cases r <;> fin_cases c <;> simp [hσt])
  · fin_cases i <;> fin_cases k <;> first | exact absurd rfl hik | skip
    all_goals
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi hki ht
      simp [Matrix.det_fin_three, Matrix.mul_apply, Fin.sum_univ_three, hki, ht]
      field_simp
      ring
  · intro μ h
    have := congrFun (congrFun h k) i
    fin_cases i <;> fin_cases k <;> first | exact absurd rfl hik | skip
    all_goals
      simp [Matrix.mul_apply, Fin.sum_univ_three] at this
      exact hi this

/-- Second flip, off-diagonal case. -/
theorem exists_herm_one_off (hσσ : ∀ x, σ (σ x) = x) (hc : ∃ c, σ c ≠ c)
    {S : Matrix (Fin 3) (Fin 3) K}
    (hS : adjN σ S = S) {i j : Fin 3} (hij : i ≠ j)
    (hii : S i i = 0) (hjj : S j j = 0) (ha : S i j ≠ 0) :
    ∃ T : Matrix (Fin 3) (Fin 3) K, adjN σ T = T ∧ (1 + T * S).det = 1 ∧
      ∀ μ : K, 1 + T * S ≠ μ • (1 : Matrix (Fin 3) (Fin 3) K) := by
  have hji : S j i = σ (S i j) := by
    have := congrFun (congrFun hS i) j
    rw [adjN_apply] at this
    rw [← this, hσσ]
  obtain ⟨c, hcσ⟩ := hc
  have hc0 : c ≠ 0 := by
    rintro rfl; exact hcσ (by simp)
  have hσc0 : σ c ≠ 0 := fun h => hc0 (by simpa [hσσ] using congrArg σ h)
  set u : K := c * (σ c)⁻¹ with hu
  have hu1 : u ≠ 1 := by
    intro h
    apply hcσ
    exact (mul_inv_eq_one₀ hσc0).1 h ▸ rfl
  have huσ : u * σ u = 1 := by
    rw [hu, map_mul, map_inv₀, hσσ]
    field_simp
  set a := S i j with hadef
  have hσa : σ a ≠ 0 := fun h => ha (by simpa [hσσ] using congrArg σ h)
  set t : K := (u - 1) * (σ a)⁻¹ with ht
  have hσt : σ t = (σ u - 1) * a⁻¹ := by
    rw [ht, map_mul, map_sub, map_one, map_inv₀, hσσ]
  refine ⟨Matrix.of fun r c => if r = i ∧ c = j then t else if r = j ∧ c = i then σ t else 0,
    ?_, ?_, ?_⟩
  · ext r c
    rw [adjN_apply]
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (fin_cases r <;> fin_cases c <;> simp [hσσ])
  · fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | skip
    all_goals
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hii hjj ha hji hadef
      simp [Matrix.det_fin_three, Matrix.mul_apply, Fin.sum_univ_three, hii, hjj, hji, ht, hσt, ← hadef]
      simp only [hσσ]
      field_simp
      linear_combination huσ
  · intro μ h
    have htσ : t * σ a = u - 1 := by rw [ht]; field_simp
    have hthird : ∀ i j : Fin 3, i ≠ j → ∃ k, k ≠ i ∧ k ≠ j := by decide
    obtain ⟨k, hki, hkj⟩ := hthird i j hij
    set T : Matrix (Fin 3) (Fin 3) K :=
      Matrix.of fun r c => if r = i ∧ c = j then t else if r = j ∧ c = i then σ t else 0 with hT
    have hQi : (1 + T * S) i i = u := by
      rw [Matrix.add_apply, Matrix.mul_apply, Finset.sum_eq_single j]
      · simp [hT, hij, hji, htσ]
      · intro l _ hl
        simp [hT, hl, hij]
      · simp
    have hQk : (1 + T * S) k k = 1 := by
      rw [Matrix.add_apply, Matrix.mul_apply]
      simp [hT, hki, hkj]
    have h1 := congrFun (congrFun h i) i
    have h2 := congrFun (congrFun h k) k
    rw [hQi] at h1
    rw [hQk] at h2
    simp at h1 h2
    exact hu1 (h1.trans h2.symm)

/-- **Second flip.** For nonzero Hermitian `S` there is a Hermitian `T` with `det (1 + T S) = 1` and
`1 + T S` non-scalar. -/
theorem exists_herm_one_nonscalar (hσσ : ∀ x, σ (σ x) = x) (hc : ∃ c, σ c ≠ c)
    {S : Matrix (Fin 3) (Fin 3) K} (hS : adjN σ S = S) (hS0 : S ≠ 0) :
    ∃ T : Matrix (Fin 3) (Fin 3) K, adjN σ T = T ∧ (1 + T * S).det = 1 ∧
      ∀ μ : K, 1 + T * S ≠ μ • (1 : Matrix (Fin 3) (Fin 3) K) := by
  by_cases hd : ∃ i, S i i ≠ 0
  · obtain ⟨i, hi⟩ := hd
    have hik : ∀ i : Fin 3, ∃ k, i ≠ k := by decide
    obtain ⟨k, hk⟩ := hik i
    exact exists_herm_one_diag σ hσσ hS hk hi
  · push Not at hd
    obtain ⟨i, j, hij⟩ : ∃ i j, S i j ≠ 0 := by
      by_contra h
      push Not at h
      exact hS0 (by ext i j; exact h i j)
    have hne : i ≠ j := by
      rintro rfl
      exact hij (hd i)
    exact exists_herm_one_off σ hσσ hc hS hne (hd i) (hd j) hij

end CFSG.LeanEval.Ore.SUn
