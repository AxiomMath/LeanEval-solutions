module

public import LeanEval.Ore.Lie.PSU.Small2.Q2.GLData3
public import LeanEval.Ore.Lie.GLNielsen.GL2b
public import LeanEval.Ore.Lie.GLNielsen.DetFix

/-!
# `glData_two_q2`: GL-level Levi data for `m = 2`, `q = 2`

`f = X² + λX + 1` (`λ² + λ + 1 = 0`) is irreducible, self-reciprocal, and `f.map σ = X² + (λ+1)X + 1`.
Non-transvections: direct form via `gl2_factor_b`; transvections: full-swap form with the explicit
factorisation `[[1,0],[1,1]] = [[0,1],[1,λ]] · [[λ+1,1],[1,0]]`.
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Small2.Q2

open Polynomial Matrix CFSG.LeanEval.Ore.GLCore CFSG.LeanEval.Ore.SUn.Small2 CFSG.LeanEval.Ore.SUn.Cell

variable {K : Type} [Field K] [Finite K] {σ : K →+* K}

theorem pA1_facts (lam : K) (hl : lam ^ 2 + lam + 1 = 0) (h2 : (2 : K) = 0)
    (hall : ∀ x : K, x = 0 ∨ x = 1 ∨ x = lam ∨ x = lam + 1) :
    (pA1 lam).Monic ∧ (pA1 lam).natDegree = 2 ∧ (pA1 lam).coeff 0 = 1 ∧ (pA1 lam).coeff 1 = lam ∧
      lam ≠ 0 ∧ Irreducible (pA1 lam) := by
  have hd : (pA1 lam).natDegree = 2 := by unfold pA1; compute_degree!
  have hmon : (pA1 lam).Monic := by unfold pA1; monicity!
  have hc0 : (pA1 lam).coeff 0 = 1 := by
    simp [pA1, coeff_X, coeff_one, coeff_X_pow, add_mul, one_mul, coeff_add, coeff_C_mul]
  have hc1 : (pA1 lam).coeff 1 = lam := by
    simp [pA1, coeff_X, coeff_one, coeff_X_pow, add_mul, one_mul, coeff_add, coeff_C_mul]
  have hlam : lam ≠ 0 := by
    intro h; rw [h] at hl; simp at hl
  refine ⟨hmon, hd, hc0, hc1, hlam, ?_⟩
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [hd]; simp
  · intro x hx
    have hx' : x ^ 2 + lam * x + 1 = 0 := by simpa [pA1] using hx
    rcases hall x with h | h | h | h <;> rw [h] at hx'
    · exact one_ne_zero (by linear_combination hx')
    · exact hlam (by linear_combination hx' - h2)
    · exact one_ne_zero (by linear_combination hx' - lam ^ 2 * h2)
    · exact hlam (by linear_combination hx' - (lam ^ 2 + lam + 1) * h2)

theorem det_fin2_of_cyc {B : Matrix (Fin 2) (Fin 2) K} {f : K[X]} (hB : IsCyc B f)
    (h0 : f.coeff 0 = 1) : B.det = 1 := by
  rw [Matrix.det_eq_sign_charpoly_coeff, hB.1, h0]; simp

theorem inv_mul_mul_fin2 {B E : Matrix (Fin 2) (Fin 2) K} (hB : IsUnit B.det) :
    B⁻¹ * (B * E) = E := by
  rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul B hB, Matrix.one_mul]

theorem detfix2 (hσ : ∀ x, σ x = x ^ 2) (hK4 : Nat.card K = 4) {B : Matrix (Fin 2) (Fin 2) K}
    {f : K[X]} (hB : IsCyc B f) (hd : f.natDegree = 2) :
    ∀ t : Kˣ, ∃ Z : Matrix (Fin 2) (Fin 2) K, Commute Z B ∧ IsUnit Z.det ∧
      σ (t * Z.det) = t * Z.det := by
  haveI : Fintype K := Fintype.ofFinite K
  refine CFSG.LeanEval.Ore.GLNielsen.detFix_of_split (σ := σ) (f := f) (p := f) (r := 1) hB
    (by simp) isCoprime_one_right ?_
  intro t
  refine ⟨t, ?_⟩
  rw [hd]
  have h3 : (t : K) ^ 3 = 1 := by
    have := FiniteField.pow_card_sub_one_eq_one (t : K) t.ne_zero
    rwa [show Fintype.card K - 1 = 3 by rw [← Nat.card_eq_fintype_card, hK4]] at this
  have h4 : (t : K) * (t : K) ^ 2 = 1 := by linear_combination h3
  simp [h4]

theorem quad_sign (h2 : (2 : K) = 0) (c : K) :
    (X ^ 2 + C c * X + 1 : K[X]) = X ^ 2 - C c * X + C 1 := by
  have hC2 : (2 : K[X]) = 0 := by
    rw [show (2 : K[X]) = C 2 from (map_ofNat C 2).symm, h2, map_zero]
  rw [map_one]
  linear_combination (C c * X) * hC2

/-- **S2 at `q = 2`.** -/
theorem glData_two_q2 {q : ℕ} (hσq : ∀ x, σ x = x ^ q) (hσ : ∀ x, σ (σ x) = x)
    (hK : Nat.card K = q ^ 2) (hq : q = 2) (l : GL (Fin 2) K)
    (hdet : (l : Matrix (Fin 2) (Fin 2) K).det = σ (l : Matrix (Fin 2) (Fin 2) K).det)
    (hnc : ∀ a : K, (l : Matrix (Fin 2) (Fin 2) K) ≠ a • 1) :
    GLData σ 2 (l : Matrix (Fin 2) (Fin 2) K) := by
  subst hq
  have hK4 : Nat.card K = 4 := by rw [hK]; norm_num
  obtain ⟨lam, hl, h2, hall⟩ := exists_lam4 hK4
  obtain ⟨hmon, hd, hc0, hc1, hlam, hirr⟩ := pA1_facts lam hl h2 hall
  have hlu : IsUnit (l : Matrix (Fin 2) (Fin 2) K).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 l.isUnit
  have hdet1 : (l : Matrix (Fin 2) (Fin 2) K).det = 1 := sigma_fixed_one hσq hlu hdet.symm
  have hσlam : σ lam = lam + 1 := by rw [hσq]; linear_combination hl - (lam + 1) * h2
  have hmap : (pA1 lam).map σ = pA2 lam := by simp [pA1, pA2, hσlam]
  have hure : UReg σ (pA1 lam) := by
    unfold UReg
    rw [hmap, frev_pA2 lam]
    exact cop_A1_A2 lam hl h2
  have hsig : σ ((pA1 lam).coeff 0) = (pA1 lam).coeff 0 := by rw [hc0, map_one]
  have hnc' : ¬ ∃ c : K, (l : Matrix (Fin 2) (Fin 2) K) = c • 1 := fun ⟨c, hc⟩ => hnc c hc
  have hunit : ∀ {B : Matrix (Fin 2) (Fin 2) K}, IsCyc B (pA1 lam) → IsUnit B.det := fun hB => by
    rw [det_fin2_of_cyc hB hc0]; exact isUnit_one
  by_cases hT : IsTransv (l : Matrix (Fin 2) (Fin 2) K)
  · refine Or.inr ⟨h2, ?_⟩
    obtain ⟨-, hsq⟩ := hT
    have e00 := congrFun (congrFun hsq 0) 0
    have e01 := congrFun (congrFun hsq 0) 1
    have e10 := congrFun (congrFun hsq 1) 0
    have e11 := congrFun (congrFun hsq 1) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply] at e00 e01 e10 e11
    set M : Matrix (Fin 2) (Fin 2) K := (l : Matrix (Fin 2) (Fin 2) K) with hMdef
    have htr : M 0 0 + M 1 1 = 0 := by
      by_contra hne
      have hb : M 0 1 = 0 := by
        have : M 0 1 * (M 0 0 + M 1 1) = 0 := by linear_combination e01 + M 0 1 * h2
        exact (mul_eq_zero.1 this).resolve_right hne
      have hc : M 1 0 = 0 := by
        have : M 1 0 * (M 0 0 + M 1 1) = 0 := by linear_combination e10 + M 1 0 * h2
        exact (mul_eq_zero.1 this).resolve_right hne
      have ha : M 0 0 = 1 := by
        have : (M 0 0 - 1) ^ 2 = 0 := by rw [hb, hc] at e00; linear_combination e00
        exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
      have hd' : M 1 1 = 1 := by
        have : (M 1 1 - 1) ^ 2 = 0 := by rw [hb, hc] at e11; linear_combination e11
        exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
      apply hnc 1
      ext i j
      fin_cases i <;> fin_cases j <;> simp [ha, hd', hb, hc]
    let T : Matrix (Fin 2) (Fin 2) K := !![1, 0; 1, 1]
    let B0 : Matrix (Fin 2) (Fin 2) K := !![0, 1; 1, lam]
    let E0 : Matrix (Fin 2) (Fin 2) K := !![lam + 1, 1; 1, 0]
    have hTBE : T = B0 * E0 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [T, B0, E0, Matrix.mul_apply, Fin.sum_univ_two] <;>
        first | ring1 | linear_combination (-lam) * h2 | linear_combination lam * h2
    have hTn : ¬ ∃ c : K, T = c • 1 :=
      CFSG.LeanEval.Ore.GLNielsen.nonscalar_of_or T (Or.inr (by simp [T]))
    have hcp : T.charpoly = M.charpoly := by
      apply CFSG.LeanEval.Ore.GLNielsen.charpoly_eq_of_tr_det
      · simp [T, Matrix.trace_fin_two]; linear_combination h2 - htr
      · rw [hdet1]; simp [T, Matrix.det_fin_two]
    have hMc := CFSG.LeanEval.Ore.GLNielsen.isCyc_charpoly_of_nonscalar M hnc'
    have hTc : IsCyc T M.charpoly := by
      have := CFSG.LeanEval.Ore.GLNielsen.isCyc_charpoly_of_nonscalar T hTn
      rwa [hcp] at this
    have hB0 : IsCyc B0 (pA1 lam) := by
      have := CFSG.LeanEval.Ore.GLNielsen.isCyc_fin_two_of B0 lam 1
        (CFSG.LeanEval.Ore.GLNielsen.nonscalar_of_or B0 (Or.inl (by simp [B0])))
        (by simp [B0, Matrix.trace_fin_two])
        (by simp [B0, Matrix.det_fin_two]; linear_combination (-1 : K) * h2)
      unfold pA1
      rw [quad_sign h2 lam]
      exact this
    have hE0 : IsCyc E0 ((pA1 lam).map σ) := by
      have := CFSG.LeanEval.Ore.GLNielsen.isCyc_fin_two_of E0 (lam + 1) 1
        (CFSG.LeanEval.Ore.GLNielsen.nonscalar_of_or E0 (Or.inl (by simp [E0])))
        (by simp [E0, Matrix.trace_fin_two])
        (by simp [E0, Matrix.det_fin_two]; linear_combination (-1 : K) * h2)
      rw [hmap]
      unfold pA2
      rw [quad_sign h2 (lam + 1)]
      exact this
    obtain ⟨B', E', hl', hB', hE'⟩ :=
      CFSG.LeanEval.Ore.GLNielsen.factor_of_similar hMc hTc hTBE hB0 hE0
    refine ⟨B', pA1 lam, hunit hB', hB', ?_, hure, hsig, detfix2 hσq hK4 hB' hd⟩
    rw [hl', inv_mul_mul_fin2 (hunit hB')]; exact hE'
  · refine Or.inl (Or.inl ?_)
    obtain ⟨B, E, hBE, hB, hE⟩ := CFSG.LeanEval.Ore.GLNielsen.gl2_factor_b hirr hmon hd
      (l : Matrix (Fin 2) (Fin 2) K) hnc' hdet1 hT (Or.inl (by rw [hc1]; exact hlam))
    refine ⟨B, pA1 lam, hunit hB, hB, ?_, hure, hsig, detfix2 hσq hK4 hB hd⟩
    rw [hBE, inv_mul_mul_fin2 (hunit hB)]; exact hE

end CFSG.LeanEval.Ore.SUn.Small2.Q2
