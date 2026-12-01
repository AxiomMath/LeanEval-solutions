module

public import LeanEval.Ore.Lie.PSp.SiegelRepair.CS.B2
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Data.Fintype.Card
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# R2 for large fields

For `Nat.card K ≠ 2` and `C ≠ 0` symmetric, there is a symmetric `B₀ = B2 i j α β γ` with `det(1 + B₀C) = 1`
and `1 + B₀C` non-scalar.  (For `Nat.card K ≥ 4` this is all of `SiegelServable`.)
-/

public section

namespace CFSG.LeanEval.Ore

open Matrix

variable {n : ℕ} {K : Type} [Field K]

lemma exists_ne_two [Finite K] (hq : Nat.card K ≠ 2) (t : K) : ∃ α : K, α ≠ 0 ∧ α ≠ t := by
  classical
  by_contra h
  push_neg at h
  haveI := Fintype.ofFinite K
  have h1 : (Finset.univ : Finset K) ⊆ {0, t} := fun x _ => by
    by_cases hx : x = 0
    · simp [hx]
    · simp [h x hx]
  have h2 := Finset.card_le_card h1
  have h3 : ({0, t} : Finset K).card ≤ 2 := Finset.card_le_two
  rw [Finset.card_univ, Fintype.card_eq_nat_card] at h2
  have h4 : 1 < Nat.card K := Finite.one_lt_card
  omega

lemma exists_third_psp (hn : 3 ≤ n) (i j : Fin n) : ∃ k : Fin n, k ≠ i ∧ k ≠ j := by
  by_contra h
  push_neg at h
  have : (Finset.univ : Finset (Fin n)) ⊆ {i, j} := fun k _ => by
    by_cases hk : k = i
    · simp [hk]
    · simp [h k hk]
  have h2 := Finset.card_le_card this
  have h3 : ({i, j} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
  simp at h2
  omega

lemma ne_one_add_B2 (hn : 3 ≤ n) (i j : Fin n) (hij : i ≠ j) (α β γ : K)
    (C : Matrix (Fin n) (Fin n) K) (h : ∃ p q, (B2 i j α β γ * C) p q ≠ 0) (d : K) :
    1 + B2 i j α β γ * C ≠ d • 1 := by
  intro e
  obtain ⟨k, hki, hkj⟩ := exists_third_psp hn i j
  obtain ⟨p, q, hpq⟩ := h
  have hk := congrFun (congrFun e k) k
  simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, mul_one,
    B2_mul_apply i j hij, hki, hkj, if_false, add_zero] at hk
  have hd : d = 1 := hk.symm
  subst hd
  apply hpq
  have := congrFun (congrFun e p) q
  simp only [Matrix.add_apply, Matrix.smul_apply, one_smul] at this
  have h' := add_eq_left.1 this
  exact h'

theorem R2_big (hn : 3 ≤ n) [Finite K] (hq : Nat.card K ≠ 2) (C : Matrix (Fin n) (Fin n) K)
    (hCs : Cᵀ = C) (hC : C ≠ 0) :
    ∃ B₀ : Matrix (Fin n) (Fin n) K, B₀ᵀ = B₀ ∧ (1 + B₀ * C).det = 1 ∧
      ∀ d : K, 1 + B₀ * C ≠ d • 1 := by
  have hsym : ∀ a b, C a b = C b a := fun a b => by
    have := congrFun (congrFun hCs b) a
    simpa using this
  obtain ⟨i0, c0, hic⟩ : ∃ i c, C i c ≠ 0 := by
    by_contra h; push_neg at h; exact hC (by ext a b; simpa using h a b)
  have hn1 : ∀ i : Fin n, ∃ j : Fin n, j ≠ i := fun i => by
    obtain ⟨k, hk, _⟩ := exists_third_psp hn i i
    exact ⟨k, hk⟩
  by_cases h1 : ∃ i, C i i = 0 ∧ ∃ c, C i c ≠ 0
  · obtain ⟨i, hii, c, hc⟩ := h1
    obtain ⟨j, hj⟩ := hn1 i
    refine ⟨B2 i j 1 0 0, B2_symm _ _ _ _ _, ?_, ne_one_add_B2 hn i j hj.symm _ _ _ C ⟨i, c, ?_⟩⟩
    · rw [det_one_add_B2]; simp [hii]
    · rw [B2_mul_apply i j hj.symm]; simpa using hc
  · push_neg at h1
    have hdiag : ∀ i, (∃ c, C i c ≠ 0) → C i i ≠ 0 := fun i hi h0 => by
      obtain ⟨c, hc⟩ := hi
      exact hc (h1 i h0 c)
    have ha : C i0 i0 ≠ 0 := hdiag i0 ⟨c0, hic⟩
    by_cases h2 : ∃ j, j ≠ i0 ∧ ∃ c, C j c ≠ 0
    · obtain ⟨j, hj, cj, hcj⟩ := h2
      have hd : C j j ≠ 0 := hdiag j ⟨cj, hcj⟩
      set a := C i0 i0 with ha_def
      set d := C j j with hd_def
      set b := C i0 j with hb_def
      have hb' : C j i0 = b := hsym _ _
      -- choose α ≠ 0 with d + α Δ ≠ 0
      obtain ⟨α, hα0, hαd⟩ : ∃ α : K, α ≠ 0 ∧ d + α * (a * d - b * b) ≠ 0 := by
        by_cases hΔ : a * d - b * b = 0
        · exact ⟨1, one_ne_zero, by simpa [hΔ] using hd⟩
        · obtain ⟨α, h0, ht⟩ := exists_ne_two hq (-d / (a * d - b * b))
          refine ⟨α, h0, fun h => ht ?_⟩
          exact (eq_div_iff hΔ).2 (by linear_combination h)
      set β := -α * a / (d + α * (a * d - b * b)) with hβ
      refine ⟨B2 i0 j α β 0, B2_symm _ _ _ _ _, ?_,
        ne_one_add_B2 hn i0 j hj.symm _ _ _ C ⟨i0, c0, ?_⟩⟩
      · rw [det_one_add_B2, hb']
        have : β * (d + α * (a * d - b * b)) = -α * a := by
          rw [hβ]; exact div_mul_cancel₀ _ hαd
        simp only [mul_zero, zero_mul, add_zero, zero_add]
        linear_combination this
      · rw [B2_mul_apply i0 j hj.symm]
        simp [hj.symm, hα0, hic]
    · push_neg at h2
      obtain ⟨j, hj⟩ := hn1 i0
      have hCj : ∀ c, C j c = 0 := fun c => by
        by_contra hc; exact hc (h2 j hj c)
      refine ⟨B2 i0 j 0 0 1, B2_symm _ _ _ _ _, ?_,
        ne_one_add_B2 hn i0 j hj.symm _ _ _ C ⟨j, c0, ?_⟩⟩
      · rw [det_one_add_B2]
        have e1 : C i0 j = 0 := by rw [hsym]; exact hCj i0
        simp [hCj, e1]
      · rw [B2_mul_apply i0 j hj.symm]
        simp [hj.symm, hj, hCj]
        exact hic

end CFSG.LeanEval.Ore
