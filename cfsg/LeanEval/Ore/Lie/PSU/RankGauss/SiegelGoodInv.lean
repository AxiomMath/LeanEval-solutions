module

public import LeanEval.Ore.Lie.PSU.RankGauss.SiegelOK

/-!
# SU₆ Siegel cell: the det flip for an invertible Hermitian `S` (scaling trick)

For invertible Hermitian `S`, `T_κ = (κ - 1) S⁻¹ + κ T₀` is Hermitian (for `κ` in the fixed field)
and `1 + T_κ S = κ (1 + T₀ S)`; one of `X, ωX` is an admissible core.
-/

public section

namespace CFSG.LeanEval.Ore.SUn

open Matrix

variable {K : Type} [Field K] [CharP K 2] {σ : K →+* K}

theorem adjN_smul'' {n : ℕ} (c : K) (M : Matrix (Fin n) (Fin n) K) :
    adjN σ (c • M) = σ c • adjN σ M := by
  ext i j; simp [adjN]

/-- the nontrivial cube roots of unity are fixed by `σ` once one is -/
theorem cube_root_fixed {ω : K} (hωσ : σ ω = ω) (hω1 : ω ≠ 1) (hω3 : ω ^ 3 = 1) {μ : K}
    (hμ1 : μ ≠ 1) (hμ3 : μ ^ 3 = 1) : σ μ = μ := by
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  have hωq : ω ^ 2 + ω + 1 = 0 := by
    have : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by linear_combination hω3
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h) hω1
    · exact h
  have hμq : μ ^ 2 + μ + 1 = 0 := by
    have : (μ - 1) * (μ ^ 2 + μ + 1) = 0 := by linear_combination hμ3
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h) hμ1
    · exact h
  have : (μ - ω) * (μ + ω + 1) = 0 := by linear_combination hμq - hωq
  rcases mul_eq_zero.1 this with h | h
  · rw [sub_eq_zero.1 h]; exact hωσ
  · -- μ = ω² = ω⁻¹, hence fixed
    have hμ : μ * ω = 1 := by
      have : μ = -(ω + 1) := by linear_combination h
      rw [this]; linear_combination (-1 : K) * hωq
    have hμe : μ = ω⁻¹ := eq_inv_of_mul_eq_one_left hμ
    rw [hμe, map_inv₀, hωσ]

theorem herm_inv (hσσ : ∀ x, σ (σ x) = x) {S : Matrix (Fin 3) (Fin 3) K} (hS : HermM σ S)
    (hSdet : S.det ≠ 0) : HermM σ S⁻¹ := by
  have hu : IsUnit S.det := isUnit_iff_ne_zero.2 hSdet
  have h : S * adjN σ S⁻¹ = 1 := by
    have := congrArg (adjN σ) (Matrix.nonsing_inv_mul S hu)
    rw [adjN_mul, adjN_one] at this
    rwa [show adjN σ S = S from hS] at this
  exact (Matrix.inv_eq_right_inv h).symm

/-- scaling: given a Hermitian `T₀` and a `σ`-fixed `κ`, produce the scaled flip. -/
theorem scaled_flip (hσσ : ∀ x, σ (σ x) = x) {S T₀ : Matrix (Fin 3) (Fin 3) K} (hS : HermM σ S)
    (hSdet : S.det ≠ 0) (hT₀ : HermM σ T₀) {κ : K} (hκ : σ κ = κ) :
    ∃ T, HermM σ T ∧ 1 + T * S = κ • (1 + T₀ * S) := by
  have hu : IsUnit S.det := isUnit_iff_ne_zero.2 hSdet
  refine ⟨(κ - 1) • S⁻¹ + κ • T₀, ?_, ?_⟩
  · unfold HermM
    rw [adjN_add, adjN_smul'', adjN_smul'', herm_inv hσσ hS hSdet, hT₀, map_sub, map_one, hκ]
  · rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.nonsing_inv_mul S hu]
    ext i j
    simp [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]
    split_ifs <;> ring

theorem okcore_one : OKcore (1 : Matrix (Fin 3) (Fin 3) K) := by
  refine ⟨Matrix.det_one, ?_, fun _ => rfl⟩
  intro μ hμ1 _ h
  apply hμ1
  have := congrFun (congrFun h 0) 0
  simpa [eq_comm] using this

theorem sq_sub_one_gen (X : Matrix (Fin 3) (Fin 3) K) (c : K) :
    (c • X - 1) * (c • X - 1) = (c * c) • (X * X) + 1 := by
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  have z : c • X + c • X = 0 := by rw [← two_smul K (c • X), h2, zero_smul]
  have gen : ∀ Y : Matrix (Fin 3) (Fin 3) K, (Y - 1) * (Y - 1) = Y * Y - (Y + Y) + 1 :=
    fun Y => by noncomm_ring
  have hY : (c • X) * (c • X) = (c * c) • (X * X) := by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  calc (c • X - 1) * (c • X - 1) = (c • X) * (c • X) - (c • X + c • X) + 1 := by
        exact gen (c • X)
    _ = (c * c) • (X * X) - (c • X + c • X) + 1 := by rw [hY]
    _ = (c * c) • (X * X) + 1 := by rw [z, sub_zero]

theorem eq_one_of_mul_add_one {c : K} (h : c * c + 1 = 0) : c = 1 := by
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  have : (c + 1) * (c + 1) = 0 := by linear_combination h + c * h2
  have := mul_self_eq_zero.1 this
  linear_combination this - h2

theorem entry_eq {c d : K} (h : c • (1 : Matrix (Fin 3) (Fin 3) K) + 1 = d • 1) : c + 1 = d := by
  have := congrFun (congrFun h 0) 0
  simpa using this

theorem good_flip_inv (hσσ : ∀ x, σ (σ x) = x) (hN : ∀ s : K, σ s = s → ∃ a, a * σ a = s)
    (hω : ∃ ω : K, σ ω = ω ∧ ω ≠ 1 ∧ ω ^ 3 = 1) {S a : Matrix (Fin 3) (Fin 3) K}
    (hS : HermM σ S) (hSdet : S.det ≠ 0) (ha : a.det = 1) :
    ∃ T : Matrix (Fin 3) (Fin 3) K, HermM σ T ∧ (1 + T * S).det = 1 ∧
      OKcore ((1 + T * S) * a) := by
  obtain ⟨ω, hωσ, hω1, hω3⟩ := hω
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  have hS0 : S ≠ 0 := by
    rintro rfl; apply hSdet; simp
  obtain ⟨T₀, hT₀, hdet⟩ := exists_herm_det σ hσσ hN hS hS0 (l := 1) (map_one σ)
  set X := (1 + T₀ * S) * a with hXdef
  have hX : X.det = 1 := by rw [hXdef, Matrix.det_mul, hdet, ha, one_mul]
  -- scaled flip by a cube root κ
  have key : ∀ κ : K, σ κ = κ → κ ^ 3 = 1 → OKcore (κ • X) →
      ∃ T : Matrix (Fin 3) (Fin 3) K, HermM σ T ∧ (1 + T * S).det = 1 ∧
        OKcore ((1 + T * S) * a) := by
    intro κ hκ hκ3 hok
    obtain ⟨T, hT, hTe⟩ := scaled_flip hσσ hS hSdet hT₀ hκ
    refine ⟨T, hT, ?_, ?_⟩
    · rw [hTe, Matrix.det_smul, hdet]; simp [hκ3]
    · rw [hTe, Matrix.smul_mul]; exact hok
  have fix1 : ∀ μ : K, μ ≠ 1 → μ ^ 3 = 1 → σ μ = μ :=
    fun μ h1 h3 => cube_root_fixed hωσ hω1 hω3 h1 h3
  by_cases hok : OKcore X
  · exact key 1 (map_one σ) (one_pow 3) (by rwa [one_smul])
  by_cases hsc : ∃ μ : K, μ ≠ 1 ∧ μ ^ 3 = 1 ∧ X = μ • (1 : Matrix (Fin 3) (Fin 3) K)
  · obtain ⟨μ, hμ1, hμ3, hXμ⟩ := hsc
    have hμ0 : μ ≠ 0 := by rintro rfl; simp at hμ3
    have hκ1 : μ⁻¹ ≠ 1 := fun h => hμ1 (by simpa using congrArg (·⁻¹) h)
    refine key μ⁻¹ (fix1 _ hκ1 (by rw [inv_pow, hμ3, inv_one])) (by rw [inv_pow, hμ3, inv_one]) ?_
    rw [hXμ, smul_smul, inv_mul_cancel₀ hμ0, one_smul]
    exact okcore_one
  · -- X is a transvection, X ≠ 1
    have htr : (X - 1) * (X - 1) = 0 ∧ X ≠ 1 := by
      by_contra hn
      apply hok
      refine ⟨hX, fun μ h1 h3 h => hsc ⟨μ, h1, h3, h⟩, fun h => ?_⟩
      by_contra hne
      exact hn ⟨h, hne⟩
    obtain ⟨hsq, hX1⟩ := htr
    have hX2 : X * X = 1 := by
      have e := sq_sub_one_gen X 1
      simp only [one_smul, mul_one] at e
      rw [hsq] at e
      have h11 : (1 : Matrix (Fin 3) (Fin 3) K) + 1 = 0 := by
        rw [← two_smul K (1 : Matrix (Fin 3) (Fin 3) K), h2, zero_smul]
      calc X * X = X * X + (1 + 1) := by rw [h11, add_zero]
        _ = (X * X + 1) + 1 := (add_assoc _ _ _).symm
        _ = 1 := by rw [← e, zero_add]
    have hω0 : ω ≠ 0 := by rintro rfl; simp at hω3
    refine key ω hωσ hω3 ⟨?_, ?_, ?_⟩
    · rw [Matrix.det_smul, hX, Fintype.card_fin, hω3, mul_one]
    · intro μ hμ1 hμ3 h
      have hXs : X = (ω⁻¹ * μ) • (1 : Matrix (Fin 3) (Fin 3) K) := by
        rw [mul_smul, ← h, smul_smul, inv_mul_cancel₀ hω0, one_smul]
      have e := sq_sub_one_gen (1 : Matrix (Fin 3) (Fin 3) K) (ω⁻¹ * μ)
      rw [← hXs, hsq, mul_one] at e
      have hc : (ω⁻¹ * μ) * (ω⁻¹ * μ) + 1 = 0 := by
        have := congrFun (congrFun e 0) 0
        simp at this
        simpa [eq_comm] using this
      apply hX1
      rw [hXs, eq_one_of_mul_add_one hc, one_smul]
    · intro h
      exfalso
      have e := sq_sub_one_gen X ω
      rw [hX2, h] at e
      exact hω1 (eq_one_of_mul_add_one (by
        have := congrFun (congrFun e 0) 0
        simp at this
        simpa [eq_comm] using this))

end CFSG.LeanEval.Ore.SUn
