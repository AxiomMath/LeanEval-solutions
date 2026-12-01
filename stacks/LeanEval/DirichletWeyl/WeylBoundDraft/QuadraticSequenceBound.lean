module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Positivity

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.QuadraticSequenceBound

open Set

/-- A quartic bound for squared norms outside a finite interval gives quadratic growth everywhere. -/
theorem exists_bound {E : Type*} [NormedAddCommGroup E] (c : ℤ → E) (R : ℝ) {K : ℝ}
    (hK : 0 ≤ K) (hlarge : ∀ n : ℤ, R ≤ |(n : ℝ)| → ‖c n‖^2 ≤ K*|(n : ℝ)|^4) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℤ, n≠0 → ‖c n‖ ≤ C*|(n : ℝ)|^2 := by
  have hl : ∀ n : ℤ, R ≤ |(n : ℝ)| → ‖c n‖ ≤ (1+K)*|(n : ℝ)|^2 := by
    intro n hn
    have hk : K ≤ (1+K)^2 :=
      (le_add_of_nonneg_left zero_le_one).trans
        (le_self_pow₀ (le_add_of_nonneg_right hK) (by decide))
    have hs : ‖c n‖^2 ≤ ((1+K)*|(n : ℝ)|^2)^2 := by
      calc
        _ ≤ K*|(n : ℝ)|^4 := hlarge n hn
        _ ≤ (1+K)^2*|(n : ℝ)|^4 := mul_le_mul_of_nonneg_right hk (by positivity)
        _ = _ := by ring
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hs
  obtain ⟨T,hT⟩ := exists_nat_gt R
  obtain ⟨F,hF⟩ := ((Set.toFinite (Icc (-(T : ℤ)) (T : ℤ))).image (fun n => ‖c n‖)).bddAbove
  refine ⟨|F|+(1+K),by positivity,fun n hn => ?_⟩
  by_cases hN : R ≤ |(n : ℝ)|
  · exact (hl n hN).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (abs_nonneg F)) (sq_nonneg _))
  · have habs : |(n : ℝ)| ≤ (T : ℝ) := (le_of_not_ge hN).trans hT.le
    have hmem : n∈Icc (-(T : ℤ)) (T : ℤ) := by
      constructor
      · exact_mod_cast (abs_le.mp habs).1
      · exact_mod_cast (abs_le.mp habs).2
    have hsmall : ‖c n‖ ≤ |F| := (hF ⟨n,hmem,rfl⟩).trans (le_abs_self F)
    have hn1 : 1 ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    have hn2 : 1 ≤ |(n : ℝ)|^2 := one_le_pow₀ hn1
    have hC : |F| ≤ |F|+(1+K) := le_add_of_nonneg_right (by positivity)
    exact hsmall.trans (hC.trans (le_mul_of_one_le_right (by positivity) hn2))

end DirichletWeylBound.QuadraticSequenceBound
