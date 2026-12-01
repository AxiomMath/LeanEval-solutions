module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PhysicalPoissonTerms

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PhysicalSingleSignZero
open Complex Real PhysicalPoissonTerms
open ZeroDyadicAssembly (Index primal modulus moduli)

/-- One literal zero-coordinate sign, with the original normalization1/c retained. -/
def term {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d : ℝ)
    (n : DyadicSeries.Scale) (b : Bool) (r : ℕ) : ℂ :=
  if hr : r=0 then 0 else
    let : NeZero r := ⟨hr⟩
    (if b then (∑'m,ZeroMinusSeries.zeroTerm (r:=r) χ T d n m)
      else (∑'m,ZeroPlusSeries.zeroTerm (r:=r) χ T d n m))/((q*r:ℕ):ℂ)

def original {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d : ℝ)
    (S : Finset Index) (b : Bool) : ℂ :=
  ∑v∈S,∑r∈moduli q (modulus v),
    (DyadicPartition.window (((q*r:ℕ):ℝ)/modulus v):ℂ)*term χ T d (primal v) b r

/-- The literal lattice zero patterns equal their genuine one-sign zero series. -/
theorem term_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d : ℝ)
    (n : DyadicSeries.Scale) (b : Bool) (r : ℕ+) :
    term χ T d n b r.val = ∑'m,FiniteFrequencyWindow.zero (positiveTerm χ T d n b r) m := by
  let : NeZero r.val := ⟨r.ne_zero⟩
  change term χ T d n b r.val =
    ∑'m,FiniteFrequencyWindow.zero (ActualFrequencyTruncation.term (r:=r.val) χ T d n b) m
  cases b
  · rw [← ZeroPlusSeries.frequencyEquiv.tsum_eq]
    simp only [zero_plus_equiv,tsum_div_const,term,dite_eq_right r.ne_zero,Bool.false_eq_true,ite_false]
  · rw [← ZeroMinusSeries.frequencyEquiv.tsum_eq]
    simp only [zero_minus_equiv,tsum_div_const,term,dite_eq_right r.ne_zero,ite_true]

theorem norm_term_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {T d : ℝ} (hT : 0<T) (hd : 0<d) (n : DyadicSeries.Scale) (b : Bool) (r : ℕ) :
    ‖term χ T d n b r‖ ≤ ActualZeroModulus.mass χ T d n b r := by
  by_cases hr : r=0
  · subst r
    simp [term,ActualZeroModulus.mass]
  let : NeZero r := ⟨hr⟩
  have hc : (0:ℝ)≤((q*r:ℕ):ℝ) := by positivity
  cases b
  · simpa only [term,ActualZeroModulus.mass,dite_eq_right hr,Bool.false_eq_true,ite_false,
      norm_div,Complex.norm_natCast] using div_le_div_of_nonneg_right
      (norm_tsum_le_tsum_norm (PhysicalZeroSum.summable_norm_plus (r:=r) χ hT hd n)) hc
  · simpa only [term,ActualZeroModulus.mass,dite_eq_right hr,ite_true,
      norm_div,Complex.norm_natCast] using div_le_div_of_nonneg_right
      (norm_tsum_le_tsum_norm (PhysicalZeroSum.summable_norm_minus (r:=r) χ hT hd n)) hc

/-- Each genuine one-sign complex zero sum is bounded by the existing actual nonnegative mass. -/
theorem norm_original_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {T d : ℝ} (hT : 0<T) (hd : 0<d) (S : Finset Index) (b : Bool) :
    ‖original χ T d S b‖ ≤ ∑v∈S,ZeroDyadicAssembly.mass χ T d v := by
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro v _
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro r _
  rw [norm_mul]
  have hw : ‖(DyadicPartition.window (((q*r:ℕ):ℝ)/modulus v):ℂ)‖≤1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (DyadicPartition.window_nonneg _)]
    exact DyadicPartition.window_le_one _
  apply ((mul_le_of_le_one_left (norm_nonneg _) hw).trans (norm_term_le χ hT hd (primal v) b r)).trans
  cases b
  · exact le_add_of_nonneg_right (ActualZeroModulus.mass_nonneg _ _ _ _ _ _)
  · exact le_add_of_nonneg_left (ActualZeroModulus.mass_nonneg _ _ _ _ _ _)

end DirichletWeylBound.PhysicalSingleSignZero
