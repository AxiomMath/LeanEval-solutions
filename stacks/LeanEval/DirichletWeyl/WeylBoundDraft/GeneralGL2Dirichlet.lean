module

public import LeanEval.DirichletWeyl.WeylBoundDraft.HeckeSquare

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

open Complex

namespace DirichletWeylBound.GeneralGL2AFE

lemma summable_positive_coefficient {A : ℕ → ℂ} {C k : ℝ}
    (hA : ∀ n : ℕ, 0 < n → ‖A n‖ ≤ C*(n : ℝ)^k)
    {s : ℂ} (hs : k+1 < s.re) :
    Summable (fun n : ℕ+ => A n.val / (n.val : ℂ)^s) := by
  apply Summable.of_norm_bounded ((HeckeSquare.summable_positive_rpow (t := k-s.re) (by linarith)).mul_left C)
  intro n
  rw [norm_div,Complex.norm_natCast_cpow_of_pos n.pos]
  calc
    _ ≤ (C*(n.val : ℝ)^k)/(n.val : ℝ)^s.re := div_le_div_of_nonneg_right (hA n.val n.pos) (by positivity)
    _ = _ := by rw [mul_div_assoc,← Real.rpow_sub (by exact_mod_cast n.pos)]

lemma LSeries_eq_positive (A : ℕ → ℂ) (s : ℂ) :
    LSeries A s = ∑' n : ℕ+, A n.val/(n.val : ℂ)^s := by
  unfold LSeries
  rw [← tsum_subtype_eq_of_support_subset (s := {n : ℕ | 0 < n})]
  · apply tsum_congr
    intro n
    exact LSeries.term_of_ne_zero (Nat.ne_of_gt n.property) A s
  · intro n hn
    by_contra h
    have h0 : n = 0 := by simpa only [Set.mem_ofPred_eq,not_lt,Nat.le_zero] using h
    subst n
    simp at hn

lemma tsum_square_coefficient {q : ℕ} {A : ℕ → ℂ} (hHecke : HeckeSquare.HeckeRelation q A)
    {C k : ℝ} (hk : 0 ≤ k) (hA : ∀ n : ℕ, 0 < n → ‖A n‖ ≤ C*(n : ℝ)^k)
    {s : ℂ} (hs : k+1 < s.re) :
    (∑' p : HeckeSquare.TripleIndex q, HeckeSquare.tripleTerm q A s p) = (LSeries A s)^2 := by
  rw [← HeckeSquare.series_identity hHecke hk hA hs]
  have h := summable_positive_coefficient hA hs
  rw [LSeries_eq_positive,pow_two,tsum_mul_tsum_of_summable_norm h.norm h.norm]
  apply tsum_congr
  intro p
  rw [Nat.cast_mul,Complex.natCast_mul_natCast_cpow]
  ring

end DirichletWeylBound.GeneralGL2AFE
