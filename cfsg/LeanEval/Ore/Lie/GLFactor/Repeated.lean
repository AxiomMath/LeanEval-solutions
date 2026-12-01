module

public import LeanEval.Ore.Lie.GLFactor.GlueWeak
public import LeanEval.Ore.Lie.GLFactor.Pattern
public import LeanEval.Ore.Lie.GLFactor.Split
public import LeanEval.Ore.Lie.GLFactor.TransvGlue
public import LeanEval.Ore.Lie.PSL.SmallField.Ge4

/-!
# `GLF.weak_factor` for `|K| ≥ 4` with a repeated eigenvalue (via `regular_LU_ge4`)

Dependencies: `regular_LU_ge4` (PSL Ge4; open only through R1 `exists_good_x_R1`), and the transvection case
`weak_factor_transv` (open).
-/

public section

namespace CFSG.LeanEval.Ore

open Matrix

variable {K : Type} [Field K] [Finite K]

/-- the transvection case: `rank (P - 1) = 1`. -/
theorem weak_factor_transv (n : ℕ) (hn : 3 ≤ n) (a lam : K) (ha : a ≠ 0) (hl : lam ≠ 0)
    (hmode : a ≠ lam ∨ (a = lam ∧ ∀ x : K, IsSquare x)) (ha1 : a ≠ 1) (hl1 : lam ≠ 1) (h2 : lam * lam ≠ 1) (h1 : a * lam ≠ 1)
    (hsq : IsSquare (a * lam ^ (n - 1))) (P : GL (Fin n) K)
    (hdet : (P : Matrix (Fin n) (Fin n) K).det = 1)
    (hrk : ((P : Matrix (Fin n) (Fin n) K) - 1).rank = 1) :
    ∃ h s g₀ : GL (Fin n) K, WeakReg (s : Matrix (Fin n) (Fin n) K) ∧
      WeakReg ((g₀ * s * g₀⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) ∧
      IsSquare ((s : Matrix (Fin n) (Fin n) K).det) ∧ IsSquare ((g₀ : Matrix (Fin n) (Fin n) K).det) ∧
      h * P * h⁻¹ = s * (g₀ * s * g₀⁻¹)⁻¹ := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  obtain ⟨h, c, hc, hT⟩ := transv_normal hn P hdet hrk
  obtain ⟨s, g₀, h1', h2', h3', h4', h5'⟩ := glue_transv ha hl hmode ha1 hl1 h2 h1 (by simpa using hsq)
    (by omega) c
  refine ⟨h, s, g₀, h1', h2', h3', h4', ?_⟩
  apply Units.ext
  rw [hT, h5']
  rfl

/-- the case `P = 1`. -/
theorem weak_factor_one (n : ℕ) (hn : 3 ≤ n) (a lam : K) (ha : a ≠ 0) (hl : lam ≠ 0)
    (ha1 : a ≠ 1) (hl1 : lam ≠ 1) (h2 : lam * lam ≠ 1) (h1 : a * lam ≠ 1)
    (hsq : IsSquare (a * lam ^ (n - 1))) :
    ∃ h s g₀ : GL (Fin n) K, WeakReg (s : Matrix (Fin n) (Fin n) K) ∧
      WeakReg ((g₀ * s * g₀⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) ∧
      IsSquare ((s : Matrix (Fin n) (Fin n) K).det) ∧ IsSquare ((g₀ : Matrix (Fin n) (Fin n) K).det) ∧
      h * (1 : GL (Fin n) K) * h⁻¹ = s * (g₀ * s * g₀⁻¹)⁻¹ := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have hd0 : ∀ i, pat k a lam i ≠ 0 := pat_ne_zero ha hl
  set s : GL (Fin (k+2)) K := dg (pat k a lam) hd0 with hs
  have hsv : (s : Matrix (Fin (k+2)) (Fin (k+2)) K) = diagonal (pat k a lam) := rfl
  have hw : WeakReg (s : Matrix (Fin (k+2)) (Fin (k+2)) K) := by
    rw [hsv]
    refine weak_of_lower _ (fun i j hij => by simp [Matrix.diagonal_apply, hij.ne]) (fun i => ?_)
      (fun i j hij => ?_)
    · simp only [Matrix.diagonal_apply_eq]; unfold pat; split_ifs <;> assumption
    · simp only [Matrix.diagonal_apply_eq]; exact pat_pair h1 h2 i j hij
  refine ⟨1, s, 1, hw, ?_, ?_, ?_, ?_⟩
  · simpa using hw
  · rw [hsv, Matrix.det_diagonal, pat_prod]; exact hsq
  · exact ⟨1, by simp⟩
  · group

/-- the generic case: `P` non-scalar, not a transvection. -/
theorem weak_factor_reg (n : ℕ) (hn : 3 ≤ n) (h4 : 4 ≤ Nat.card K) (a lam : K) (ha : a ≠ 0) (hl : lam ≠ 0)
    (hmode : a ≠ lam ∨ (a = lam ∧ ∀ x : K, IsSquare x)) (ha1 : a ≠ 1) (hl1 : lam ≠ 1) (h2 : lam * lam ≠ 1) (h1 : a * lam ≠ 1)
    (hsq : IsSquare (a * lam ^ (n - 1))) (P : GL (Fin n) K)
    (hdet : (P : Matrix (Fin n) (Fin n) K).det = 1)
    (hnc : ∀ c : K, (P : Matrix (Fin n) (Fin n) K) ≠ c • 1)
    (hrk : ((P : Matrix (Fin n) (Fin n) K) - 1).rank ≠ 1) :
    ∃ h s g₀ : GL (Fin n) K, WeakReg (s : Matrix (Fin n) (Fin n) K) ∧
      WeakReg ((g₀ * s * g₀⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) ∧
      IsSquare ((s : Matrix (Fin n) (Fin n) K).det) ∧ IsSquare ((g₀ : Matrix (Fin n) (Fin n) K).det) ∧
      h * P * h⁻¹ = s * (g₀ * s * g₀⁻¹)⁻¹ := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  set A : Matrix.SpecialLinearGroup (Fin (k+2)) K := ⟨(P : Matrix (Fin (k+2)) (Fin (k+2)) K), hdet⟩ with hAdef
  have hA : A ∉ Subgroup.center (Matrix.SpecialLinearGroup (Fin (k+2)) K) := by
    intro hc
    obtain ⟨r, _, hr⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 hc
    apply hnc r
    have hPs : (P : Matrix (Fin (k+2)) (Fin (k+2)) K) = Matrix.scalar (Fin (k+2)) r := hr.symm
    rw [hPs]
    simp [Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
  obtain ⟨Pm, L, U, hL, hU, hAeq⟩ := regular_LU_ge4 (k+2) hn K h4 A hA hrk
  obtain ⟨s, g₀, hs, hg, hsq', hg₀, hE⟩ := glue_weak ha hl hmode ha1 hl1 h2 h1
    (by simpa using hsq) L U hL hU
  refine ⟨Pm⁻¹, s, g₀, hs, hg, hsq', hg₀, ?_⟩
  apply Units.ext
  rw [hE, Units.val_mul, Units.val_mul]
  have hAP : (P : Matrix (Fin (k+2)) (Fin (k+2)) K) = (Pm : Matrix (Fin (k+2)) (Fin (k+2)) K) * (L * U) *
      ((Pm⁻¹ : GL (Fin (k+2)) K) : Matrix (Fin (k+2)) (Fin (k+2)) K) := hAeq
  rw [hAP]
  have h1' : ((Pm⁻¹ : GL (Fin (k+2)) K) : Matrix (Fin (k+2)) (Fin (k+2)) K) * (Pm : Matrix (Fin (k+2)) (Fin (k+2)) K) = 1 := by
    rw [← Units.val_mul]; simp
  have h2' : (Pm : Matrix (Fin (k+2)) (Fin (k+2)) K) * ((Pm⁻¹ : GL (Fin (k+2)) K) : Matrix (Fin (k+2)) (Fin (k+2)) K) = 1 := by
    rw [← Units.val_mul]; simp
  have e : ((Pm⁻¹⁻¹ : GL (Fin (k+2)) K) : Matrix (Fin (k+2)) (Fin (k+2)) K) = (Pm : Matrix (Fin (k+2)) (Fin (k+2)) K) := by simp
  rw [e]
  calc ((Pm⁻¹ : GL (Fin (k+2)) K) : Matrix (Fin (k+2)) (Fin (k+2)) K) *
        ((Pm : Matrix (Fin (k+2)) (Fin (k+2)) K) * (L * U) * ((Pm⁻¹ : GL (Fin (k+2)) K) : Matrix (Fin (k+2)) (Fin (k+2)) K)) *
        (Pm : Matrix (Fin (k+2)) (Fin (k+2)) K)
      = (((Pm⁻¹ : GL (Fin (k+2)) K) : Matrix (Fin (k+2)) (Fin (k+2)) K) * (Pm : Matrix (Fin (k+2)) (Fin (k+2)) K)) * (L * U) *
        (((Pm⁻¹ : GL (Fin (k+2)) K) : Matrix (Fin (k+2)) (Fin (k+2)) K) * (Pm : Matrix (Fin (k+2)) (Fin (k+2)) K)) := by
        simp only [Matrix.mul_assoc]
    _ = L * U := by rw [h1']; simp

/-- all cases, given pattern data. -/
theorem weak_factor_pat (n : ℕ) (hn : 3 ≤ n) (h4 : 4 ≤ Nat.card K) (a lam : K) (ha : a ≠ 0) (hl : lam ≠ 0)
    (hmode : a ≠ lam ∨ (a = lam ∧ ∀ x : K, IsSquare x)) (ha1 : a ≠ 1) (hl1 : lam ≠ 1)
    (h2 : lam * lam ≠ 1) (h1 : a * lam ≠ 1) (hsq : IsSquare (a * lam ^ (n - 1)))
    (P : GL (Fin n) K) (hdet : (P : Matrix (Fin n) (Fin n) K).det = 1)
    (hP : P = 1 ∨ ∀ c : K, (P : Matrix (Fin n) (Fin n) K) ≠ c • 1) :
    ∃ h s g₀ : GL (Fin n) K, WeakReg (s : Matrix (Fin n) (Fin n) K) ∧
      WeakReg ((g₀ * s * g₀⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) ∧
      IsSquare ((s : Matrix (Fin n) (Fin n) K).det) ∧ IsSquare ((g₀ : Matrix (Fin n) (Fin n) K).det) ∧
      h * P * h⁻¹ = s * (g₀ * s * g₀⁻¹)⁻¹ := by
  rcases hP with rfl | hnc
  · exact weak_factor_one n hn a lam ha hl ha1 hl1 h2 h1 hsq
  · by_cases hrk : ((P : Matrix (Fin n) (Fin n) K) - 1).rank = 1
    · exact weak_factor_transv n hn a lam ha hl hmode ha1 hl1 h2 h1 hsq P hdet hrk
    · exact weak_factor_reg n hn h4 a lam ha hl hmode ha1 hl1 h2 h1 hsq P hdet hnc hrk

/-- `q ≥ 7`, or `q = 5` and `n` odd. -/
theorem weak_factor_rep (n : ℕ) (hn : 3 ≤ n) (hq : (Odd n ∧ 5 ≤ Nat.card K) ∨ 7 ≤ Nat.card K)
    (P : GL (Fin n) K) (hdet : (P : Matrix (Fin n) (Fin n) K).det = 1)
    (hP : P = 1 ∨ ∀ c : K, (P : Matrix (Fin n) (Fin n) K) ≠ c • 1) :
    ∃ h s g₀ : GL (Fin n) K, WeakReg (s : Matrix (Fin n) (Fin n) K) ∧
      WeakReg ((g₀ * s * g₀⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) ∧
      IsSquare ((s : Matrix (Fin n) (Fin n) K).det) ∧ IsSquare ((g₀ : Matrix (Fin n) (Fin n) K).det) ∧
      h * P * h⁻¹ = s * (g₀ * s * g₀⁻¹)⁻¹ := by
  obtain ⟨a, lam, ha, hl, hne, ha1, hl1, h2, h1, hsq⟩ := exists_pattern (K := K) n hn hq
  exact weak_factor_pat n hn (by omega) a lam ha hl (Or.inl hne) ha1 hl1 h2 h1 hsq P hdet hP

theorem isSquare_of_even_card (he : Even (Nat.card K)) (x : K) : IsSquare x := by
  classical
  haveI := Fintype.ofFinite K
  obtain ⟨m, hm⟩ := he
  refine ⟨x ^ m, ?_⟩
  have h := FiniteField.pow_card x
  rw [Nat.card_eq_fintype_card] at hm
  rw [hm, pow_add] at h
  exact h.symm

theorem exists_nontriv_elem (h4 : 4 ≤ Nat.card K) : ∃ w : K, w ≠ 0 ∧ w ≠ 1 ∧ w * w ≠ 1 := by
  classical
  haveI := Fintype.ofFinite K
  by_contra hcon
  push Not at hcon
  have hsub : (Finset.univ : Finset K) ⊆ {0, 1, -1} := by
    intro x _
    by_cases h0 : x = 0
    · simp [h0]
    by_cases h1 : x = 1
    · simp [h1]
    have := hcon x h0 h1
    rcases mul_self_eq_one_iff.1 this with h | h <;> simp [h]
  have := Finset.card_le_card hsub
  have h3 : ({0, 1, -1} : Finset K).card ≤ 3 := by
    refine (Finset.card_insert_le _ _).trans ?_
    have := Finset.card_insert_le (1 : K) {-1}
    simp at this ⊢
    omega
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at this
  omega

/-- `|K| = 4` (char 2, every element is a square), constant pattern `(ω, …, ω)`. -/
theorem weak_factor_four (n : ℕ) (hn : 3 ≤ n) (h4 : Nat.card K = 4)
    (P : GL (Fin n) K) (hdet : (P : Matrix (Fin n) (Fin n) K).det = 1)
    (hP : P = 1 ∨ ∀ c : K, (P : Matrix (Fin n) (Fin n) K) ≠ c • 1) :
    ∃ h s g₀ : GL (Fin n) K, WeakReg (s : Matrix (Fin n) (Fin n) K) ∧
      WeakReg ((g₀ * s * g₀⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) ∧
      IsSquare ((s : Matrix (Fin n) (Fin n) K).det) ∧ IsSquare ((g₀ : Matrix (Fin n) (Fin n) K).det) ∧
      h * P * h⁻¹ = s * (g₀ * s * g₀⁻¹)⁻¹ := by
  have hall := isSquare_of_even_card (K := K) (by rw [h4]; decide)
  obtain ⟨w, hw0, hw1, hw2⟩ := exists_nontriv_elem (K := K) (by omega)
  exact weak_factor_pat n hn (by omega) w w hw0 hw0 (Or.inr ⟨rfl, hall⟩) hw1 hw1 hw2 hw2 (hall _) P hdet hP

end CFSG.LeanEval.Ore
