module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.ES.PZ.Region
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.ES.PZ.IdentBounds

set_option maxSynthPendingDepth 3

@[expose] public section

namespace RamanujanPetersson

lemma sinv_mul_upper (a x d : ℤ) :
    matSinv * !![a, x; 0, d] = !![0, d; -a, -x] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matSinv, matS, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]

lemma neg_upper (a x d : ℤ) : -(!![a, x; 0, d] : Mat2) = !![-a, -x; 0, -d] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

lemma neg_sinv (a x d : ℤ) : -(!![0, d; -a, -x] : Mat2) = !![0, -d; a, x] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- summand, in closed form. -/
lemma upper_summand (a x d : ℤ) (ha : 0 < a) (hd : 0 < d) :
    pzHat pzFun !![a, x; 0, d] - pzHat pzFun (matSinv * !![a, x; 0, d])
    = (if 0 ≤ x ∧ x ≤ d - a then wt2 (a - d = -x) (-x = 0) (1 / 6) else 0)
      + (if a ≤ d ∧ -a ≤ x ∧ x ≤ 0 then wt3 (0 = -x) (-x = a) (a = d) else 0)
      + (if d ≤ a ∧ -d ≤ x ∧ x ≤ 0 then wt3 (0 = -x) (-x = d) (d = a) else 0) := by
  rw [sinv_mul_upper, pzHat, pzHat, neg_upper, neg_sinv]
  simp only [pzFun, pzT1, pzT2, pzT3, pzT4]
  simp
  simp (disch := omega) only [if_neg]
  simp only [sub_zero, zero_sub, neg_neg, zero_add, add_zero]
  split_ifs <;> first | (exfalso; omega) | ring

/-- closed form of the summand -/
def upperG (a d x : ℤ) : ℚ :=
  (if 0 ≤ x ∧ x ≤ d - a then wt2 (a - d = -x) (-x = 0) (1 / 6) else 0)
    + (if a ≤ d ∧ -a ≤ x ∧ x ≤ 0 then wt3 (0 = -x) (-x = a) (a = d) else 0)
    + (if d ≤ a ∧ -d ≤ x ∧ x ≤ 0 then wt3 (0 = -x) (-x = d) (d = a) else 0)

lemma upperG_zero_of {a d x : ℤ} (ha : 0 < a) (hd : 0 < d) (h : x < -d ∨ d ≤ x) :
    upperG a d x = 0 := by
  unfold upperG
  simp (disch := omega) only [if_neg, add_zero]

macro "upper_eval" : tactic =>
  `(tactic| (simp only [upperG, wt2, wt3]
             simp (disch := omega) only [if_pos, if_neg]
             norm_num))

lemma upperG_two (a d r : ℤ) (ha : 0 < a) (hd : 0 < d) (hr0 : 0 ≤ r) (hr : r < d) :
    upperG a d (r - d) + upperG a d r = 1 := by
  rcases lt_trichotomy a d with h | h | h
  · rcases eq_or_lt_of_le hr0 with h0 | h0
    · subst h0; upper_eval
    · rcases lt_trichotomy r (d - a) with h1 | h1 | h1
      · upper_eval
      · upper_eval
      · upper_eval
  · subst h
    rcases eq_or_lt_of_le hr0 with h0 | h0
    · subst h0; upper_eval
    · upper_eval
  · rcases eq_or_lt_of_le hr0 with h0 | h0
    · subst h0; upper_eval
    · upper_eval

lemma upperG_finsum (a d r : ℤ) (ha : 0 < a) (hd : 0 < d) (hr0 : 0 ≤ r) (hr : r < d) :
    ∑ᶠ k : ℤ, upperG a d (r + k * d) = 1 := by
  rw [finsum_eq_sum_of_support_subset (s := {-1, 0})]
  · rw [Finset.sum_pair (by norm_num)]
    have := upperG_two a d r ha hd hr0 hr
    simpa [sub_eq_add_neg, add_comm] using this
  · intro k hk
    by_contra hk'
    apply hk
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or] at hk'
    apply upperG_zero_of ha hd
    rcases lt_or_gt_of_ne hk'.1 with h | h
    · left; nlinarith
    · right; have : 1 ≤ k := by omega
      nlinarith

/-- (A) on the upper triangular `T`-orbits. -/
theorem pzHat_upper_sum' (a d b : ℤ) (ha : 0 < a) (hd : 0 < d) :
    ∑ᶠ k : ℤ, (pzHat pzFun !![a, b + k * d; 0, d]
        - pzHat pzFun (matSinv * !![a, b + k * d; 0, d])) = 1 := by
  simp_rw [upper_summand a _ d ha hd]
  change ∑ᶠ k : ℤ, upperG a d (b + k * d) = 1
  have hq := Int.emod_add_mul_ediv b d
  rw [← finsum_comp_equiv (Equiv.subRight (b / d))]
  have := upperG_finsum a d (b % d) ha hd (Int.emod_nonneg _ hd.ne') (Int.emod_lt_of_pos _ hd)
  rw [← this]
  refine finsum_congr fun k => ?_
  congr 1
  simp only [Equiv.subRight_apply]
  nlinarith

end RamanujanPetersson
