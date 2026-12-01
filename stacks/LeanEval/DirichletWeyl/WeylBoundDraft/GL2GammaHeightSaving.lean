module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GL2GammaFullIntegral

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.GL2GammaDerivative

open Complex MeasureTheory Set Filter

lemma exists_mixedJet_negative_bound (n j k : ℕ) (hj : 1 ≤ j) (hn : 1 ≤ n ∨ 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (t y : ℝ),
      4 ≤ |t| → 0 < y →
      y^k*‖iteratedDeriv n (fun u : ℝ => iteratedDeriv k (GL2AFEWeight.weight χ j u) y) t‖ ≤
        C*(1+|t|)^(-(j : ℝ)/4)*y^(1/4 : ℝ)/|t|^n := by
  obtain ⟨C,hC,hb⟩ := exists_full_negative_integral_bound n j k hj
  refine ⟨(2*Real.pi)⁻¹*C,by positivity,?_⟩
  intro q χ t y ht hy
  have he := congrArg norm (mixedJet_eq_negative_line χ j hj k n hn (δ := 1/4) (by norm_num) le_rfl hy t)
  simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hy,
    abs_of_pos (by positivity : 0 < (2*Real.pi)⁻¹)] at he
  rw [← neg_div] at he
  rw [he]
  have hmass := (norm_integral_le_integral_norm _).trans (hb q χ t y ht hy)
  exact (mul_le_mul_of_nonneg_left hmass (by positivity : 0 ≤ (2*Real.pi)⁻¹)).trans_eq (by ring)

lemma exists_mixedJet_positive_bound (n j k m : ℕ) (hj : 1 ≤ j) (hm : 1 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (t y : ℝ),
      4 ≤ |t| → 0 < y →
      y^k*‖iteratedDeriv n (fun u : ℝ => iteratedDeriv k (GL2AFEWeight.weight χ j u) y) t‖ ≤
        C*(1+|t|)^(2*j*m)*y^(-(2*(m : ℝ)))/|t|^n := by
  obtain ⟨C,hC,hb⟩ := exists_full_positive_integral_bound n j k m hj hm
  have hmR : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  refine ⟨(2*Real.pi)⁻¹*C,by positivity,?_⟩
  intro q χ t y ht hy
  have he := congrArg norm (mixedJet_eq_positive_line χ j hj k n (c := 2*(m : ℝ)) (by positivity) hy t)
  simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hy,
    abs_of_pos (by positivity : 0 < (2*Real.pi)⁻¹)] at he
  rw [he]
  have hmass := (norm_integral_le_integral_norm _).trans (hb q χ t y ht hy)
  exact (mul_le_mul_of_nonneg_left hmass (by positivity : 0 ≤ (2*Real.pi)⁻¹)).trans_eq (by ring)

/-- Genuine all-order spectral height savings with arbitrary natural-y decay, uniform in q and χ. -/
theorem exists_mixedJet_height_decay (n j k : ℕ) (hj : 1 ≤ j) (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (t y : ℝ),
      4 ≤ |t| → 0 < y →
      y^k*‖iteratedDeriv n (fun u : ℝ => iteratedDeriv k (GL2AFEWeight.weight χ j u) y) t‖ ≤
        C*(1+y/(1+|t|)^j)^(-A)/|t|^n := by
  rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
  · obtain ⟨C,hC,hb⟩ := GL2AFEWeightFullDerivative.exists_iteratedDeriv_full_decay j hj k A hA
    refine ⟨C,hC,?_⟩
    intro q χ t y _ hy
    simpa only [iteratedDeriv_zero,pow_zero,div_one] using hb q χ t y hy
  obtain ⟨C,hC,hsmall⟩ := exists_mixedJet_negative_bound n j k hj (Or.inl hn)
  obtain ⟨r,hr⟩ := exists_nat_gt A
  let m := r+1
  have hm : 1 ≤ m := by omega
  have hAm : A ≤ 2*(m : ℝ) := by dsimp [m]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) r]
  obtain ⟨D,hD,hlarge⟩ := exists_mixedJet_positive_bound n j k m hj hm
  refine ⟨max (1+C) D*2^A,by positivity,?_⟩
  intro q χ t y ht hy
  have hH : 0 < 1+|t| := by positivity
  have ht0 : 0 < |t|^n := pow_pos (by linarith) n
  let F := y^k*‖iteratedDeriv n (fun u : ℝ => iteratedDeriv k (GL2AFEWeight.weight χ j u) y) t‖
  have hs : F*|t|^n ≤ 1+C*(y/(1+|t|)^j)^(1/4 : ℝ) := by
    have hb := (le_div_iff₀ ht0).mp (hsmall q χ t y ht hy)
    rw [GL2AFEWeightResidue.scaled_rpow hH hy]
    have he : -(j : ℝ)*(1/4 : ℝ) = -(j : ℝ)/4 := by ring
    rw [he]
    dsimp [F]
    nlinarith
  have hl : F*|t|^n ≤ D*(y/(1+|t|)^j)^(-(2*(m : ℝ))) := by
    have hb := (le_div_iff₀ ht0).mp (hlarge q χ t y ht hy)
    rw [GL2AFEWeightResidue.scaled_rpow hH hy]
    have he : -(j : ℝ)*(-(2*(m : ℝ))) = ((2*j*m : ℕ) : ℝ) := by push_cast; ring
    rw [he,Real.rpow_natCast]
    simpa only [F,mul_assoc] using hb
  have h := GL2AFEWeightResidue.full_decay_of_two_bounds (by positivity : 0 < y/(1+|t|)^j)
    hC.le hD.le (by norm_num : (0 : ℝ)≤1/4) hA.le hAm hs hl
  exact (le_div_iff₀ ht0).mpr h

/-- The uniform y version used for centered growing-width packets. -/
theorem exists_mixedJet_height_bound (n j k : ℕ) (hj : 1 ≤ j) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (t y : ℝ),
      4 ≤ |t| → 0 < y →
      y^k*‖iteratedDeriv n (fun u : ℝ => iteratedDeriv k (GL2AFEWeight.weight χ j u) y) t‖ ≤
        C/|t|^n := by
  obtain ⟨C,hC,hb⟩ := exists_mixedJet_height_decay n j k hj 1 (by norm_num)
  refine ⟨C,hC,?_⟩
  intro q χ t y ht hy
  apply (hb q χ t y ht hy).trans
  have hpow : (1+y/(1+|t|)^j)^(-(1 : ℝ)) ≤ 1 := by
    rw [Real.rpow_neg_one]
    exact inv_le_one_of_one_le₀ (by
      have : 0 ≤ y/(1+|t|)^j := by positivity
      linarith)
  calc
    _ ≤ C*1/|t|^n := by gcongr
    _ = _ := by ring

end DirichletWeylBound.GL2GammaDerivative
