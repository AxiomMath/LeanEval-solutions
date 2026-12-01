module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ZeroDyadicAssembly
public import LeanEval.DirichletWeyl.WeylBoundDraft.NormalizedDyadicWeight

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PhysicalZeroSum
open Complex Real MeasureTheory
open ZeroDyadicAssembly (Index primal modulus moduli)

/-- Absolute summability of the original zero-plus series follows directly from Poisson. -/
theorem summable_norm_plus {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) {T d : ℝ} (hT : 0<T) (hd : 0<d)
    (n : DyadicSeries.Scale) : Summable (fun m => ‖ZeroPlusSeries.zeroTerm (r := r) χ T d n m‖) := by
  have h := (NormalizedDyadicWeight.absolute_summability_plus (r := r) χ hT hd n).2
  have he := ZeroPlusSeries.frequencyEquiv.summable_iff.mpr h
  have hi := he.indicator {m | m.1*m.2.1*m.2.2=0}
  refine (summable_congr (fun m => ?_)).mpr hi
  simp only [Set.indicator, Set.mem_ofPred_eq, Function.comp_apply, ZeroPlusSeries.zeroTerm,
    ZeroPlusSeries.plusTerm, ZeroPlusSeries.arithmeticTerm]
  split_ifs
  · rfl
  · exact norm_zero

/-- The reflected first frequency and parity factor are retained in the minus series. -/
theorem summable_norm_minus {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) {T d : ℝ} (hT : 0<T) (hd : 0<d)
    (n : DyadicSeries.Scale) : Summable (fun m => ‖ZeroMinusSeries.zeroTerm (r := r) χ T d n m‖) := by
  have h := (NormalizedDyadicWeight.absolute_summability_minus (r := r) χ hT hd n).2
  have he := ZeroPlusSeries.frequencyEquiv.summable_iff.mpr h
  have hi := he.indicator {m | m.1*m.2.1*m.2.2=0}
  refine (summable_congr (fun m => ?_)).mpr hi
  simp only [Set.indicator, Set.mem_ofPred_eq, Function.comp_apply, ZeroMinusSeries.zeroTerm,
    ZeroMinusSeries.minusTerm, ZeroFrequencyDecay.arithmeticTerm]
  split_ifs
  · rfl
  · exact norm_zero

/-- Both genuine zero-frequency contributions with the original external modulus weight. -/
def term {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d : ℝ)
    (n : DyadicSeries.Scale) (r : ℕ) : ℂ :=
  if hr : r=0 then 0 else
    let : NeZero r := ⟨hr⟩
    ((∑'m,ZeroPlusSeries.zeroTerm (r := r) χ T d n m)+
      (∑'m,ZeroMinusSeries.zeroTerm (r := r) χ T d n m))/((q*r:ℕ):ℂ)

/-- The real smooth dyadic modulus cutoff, including every zero-coordinate pattern. -/
def original {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d : ℝ) (S : Finset Index) : ℂ :=
  ∑ v∈S,∑ r∈moduli q (modulus v),
    (DyadicPartition.window (((q*r:ℕ):ℝ)/modulus v):ℂ)*term χ T d (primal v) r

theorem norm_term_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {T d : ℝ} (hT : 0<T) (hd : 0<d) (n : DyadicSeries.Scale) (r : ℕ) :
    ‖term χ T d n r‖≤ActualZeroModulus.mass χ T d n false r+ActualZeroModulus.mass χ T d n true r := by
  by_cases hr : r=0
  · subst r
    simp [term,ActualZeroModulus.mass]
  let : NeZero r := ⟨hr⟩
  have hc : (0:ℝ)<((q*r:ℕ):ℝ) := by exact_mod_cast (Nat.mul_pos (NeZero.pos q) (NeZero.pos r))
  have hp := norm_tsum_le_tsum_norm (summable_norm_plus (r := r) χ hT hd n)
  have hm := norm_tsum_le_tsum_norm (summable_norm_minus (r := r) χ hT hd n)
  unfold term ActualZeroModulus.mass
  simp only [dite_eq_right hr, Bool.false_eq_true, ite_false, ite_true, norm_div, Complex.norm_natCast]
  rw [← add_div]
  exact div_le_div_of_nonneg_right ((norm_add_le _ _).trans (add_le_add hp hm)) hc.le

/-- The actual complex sum is dominated by the previously defined actual zero mass. -/
theorem norm_original_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {T d : ℝ} (hT : 0<T) (hd : 0<d) (S : Finset Index) :
    ‖original χ T d S‖≤∑v∈S,ZeroDyadicAssembly.mass χ T d v := by
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro v hv
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro r hr
  rw [norm_mul]
  have hw : ‖(DyadicPartition.window (((q*r:ℕ):ℝ)/modulus v):ℂ)‖≤1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (DyadicPartition.window_nonneg _)]
    exact DyadicPartition.window_le_one _
  exact (mul_le_of_le_one_left (norm_nonneg _) hw).trans (norm_term_le χ hT hd (primal v) r)

end DirichletWeylBound.PhysicalZeroSum
