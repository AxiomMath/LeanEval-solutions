module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualPlusPhysicalSum
public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualMinusPhysicalSum
public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualFrequencyTruncation
public import LeanEval.DirichletWeyl.WeylBoundDraft.PhysicalZeroSum
public import LeanEval.DirichletWeyl.WeylBoundDraft.PhysicalDyadicIndices
public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteFrequencyWindow

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PhysicalPoissonTerms
open Complex Real HOctantPoisson PhysicalDyadicIndices

/-- Actual completeSum/c Fourier summand at a genuinely positive complementary modulus. -/
def positiveTerm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d : ℝ)
    (n : DyadicSeries.Scale) (b : Bool) (r : ℕ+) (m : Frequency) : ℂ :=
  let : NeZero r.val := ⟨r.ne_zero⟩
  ActualFrequencyTruncation.term (r := r.val) χ T d n b m

lemma summable_norm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {T d : ℝ}
    (hT : 0<T) (hd : 0<d) (n : DyadicSeries.Scale) (b : Bool) (r : ℕ+) :
    Summable (fun m => ‖positiveTerm χ T d n b r m‖) := by
  let : NeZero r.val := ⟨r.ne_zero⟩
  dsimp only [positiveTerm]
  cases b
  · simp only [ActualFrequencyTruncation.term_plus,norm_div]
    exact (NormalizedDyadicWeight.absolute_summability_plus (r := r.val) χ hT hd n).2.div_const _
  · simp only [ActualFrequencyTruncation.term_minus,norm_div]
    exact (NormalizedDyadicWeight.absolute_summability_minus (r := r.val) χ hT hd n).2.div_const _

lemma frequency_eq (q : ℕ) (e : Signs) (w : GlobalHSeries.Index) :
    TriplePhaseFourier.frequency (StationaryRemainderRange.modulus q w)
      (StationaryRemainderRange.frequencies e w)=
      MultidimensionalPoisson.latticePoint 3 (((q*w.2.2.val:ℕ):ℝ)⁻¹)
        (octant e (HActualMellin.frequency w)) := by
  ext i
  simp [TriplePhaseFourier.frequency,StationaryRemainderRange.frequencies,
    StationaryRemainderRange.modulus_eq,MultidimensionalPoisson.latticePoint,
    div_eq_mul_inv,mul_comm]

lemma plus_physical {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d : ℝ)
    (v : NonoscillatoryDyadicAssembly.Index) (e : Signs) (w : GlobalHSeries.Index) :
    ActualPlusPhysicalSum.originalTerm χ T d v e w=
      (StationaryRemainderRange.cutoff q (NonoscillatoryDyadicAssembly.dual v) (NonoscillatoryDyadicAssembly.modulus v) w:ℂ)*
        positiveTerm χ T d (NonoscillatoryDyadicAssembly.primal v) false w.2.2 (octant e (HActualMellin.frequency w)) := by
  unfold ActualPlusPhysicalSum.originalTerm positiveTerm ActualFrequencyTruncation.term
  rw [frequency_eq,StationaryRemainderRange.modulus_eq]
  simp only [Bool.false_eq_true,ite_false]
  ring

lemma minus_physical {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d : ℝ)
    (v : NonoscillatoryDyadicAssembly.Index) (e : Signs) (w : GlobalHSeries.Index) :
    ActualMinusPhysicalSum.term χ T d v e w=
      (StationaryRemainderRange.cutoff q (NonoscillatoryDyadicAssembly.dual v) (NonoscillatoryDyadicAssembly.modulus v) w:ℂ)*
        positiveTerm χ T d (NonoscillatoryDyadicAssembly.primal v) true w.2.2 (octant e (HActualMellin.frequency w)) := by
  unfold ActualMinusPhysicalSum.term positiveTerm ActualFrequencyTruncation.term
  rw [frequency_eq,StationaryRemainderRange.modulus_eq]
  simp only [ite_true,ActualMinusPhysicalSum.arithmetic,ActualFrequencyTruncation.reflect]
  ring

lemma encode_primal (p : Base) (k : Fin 3 → ℕ) : NonoscillatoryDyadicAssembly.primal (encode p k)=p.1 := rfl
lemma encode_dual (p : Base) (k : Fin 3 → ℕ) :
    NonoscillatoryDyadicAssembly.dual (encode p k)=fun i => (2:ℝ)^(k i) := by
  funext i
  fin_cases i <;> rfl
lemma encode_modulus (p : Base) (k : Fin 3 → ℕ) : NonoscillatoryDyadicAssembly.modulus (encode p k)=(2:ℝ)^p.2 := rfl
lemma zeroEncode_primal (p : Base) : ZeroDyadicAssembly.primal (zeroEncode p)=p.1 := rfl
lemma zeroEncode_modulus (p : Base) : ZeroDyadicAssembly.modulus (zeroEncode p)=(2:ℝ)^p.2 := rfl

lemma all_nonzero_iff (m : Frequency) : (∀i,m i≠0) ↔ m 0*m 1*m 2≠0 := by
  constructor
  · intro h;exact mul_ne_zero (mul_ne_zero (h 0) (h 1)) (h 2)
  · intro h i
    have hh := mul_ne_zero_iff.mp h
    have hh' := mul_ne_zero_iff.mp hh.1
    fin_cases i <;> tauto

lemma zero_plus_equiv {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (T d : ℝ) (n : DyadicSeries.Scale) (m : ZeroFrequencyDecay.Frequency) :
    FiniteFrequencyWindow.zero (ActualFrequencyTruncation.term (r := r) χ T d n false)
      (ZeroPlusSeries.frequencyEquiv m)=ZeroPlusSeries.zeroTerm (r := r) χ T d n m/((q*r:ℕ):ℂ) := by
  simp only [FiniteFrequencyWindow.zero,all_nonzero_iff]
  simp only [ZeroPlusSeries.frequencyEquiv_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  by_cases hm : m.1*m.2.1*m.2.2=0
  · simp [hm,ActualFrequencyTruncation.term_plus,ZeroPlusSeries.zeroTerm,ZeroPlusSeries.plusTerm,
      ZeroPlusSeries.arithmeticTerm,ZeroPlusSeries.frequencyEquiv_apply]
  · simp [hm,ZeroPlusSeries.zeroTerm]

lemma zero_minus_equiv {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (T d : ℝ) (n : DyadicSeries.Scale) (m : ZeroFrequencyDecay.Frequency) :
    FiniteFrequencyWindow.zero (ActualFrequencyTruncation.term (r := r) χ T d n true)
      (ZeroMinusSeries.frequencyEquiv m)=ZeroMinusSeries.zeroTerm (r := r) χ T d n m/((q*r:ℕ):ℂ) := by
  simp only [FiniteFrequencyWindow.zero,all_nonzero_iff]
  simp only [ZeroMinusSeries.frequencyEquiv_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  by_cases hm : m.1*m.2.1*m.2.2=0
  · simp [hm,ActualFrequencyTruncation.term_minus,ZeroMinusSeries.zeroTerm,ZeroMinusSeries.minusTerm,
      ZeroFrequencyDecay.arithmeticTerm,ZeroMinusSeries.frequencyEquiv_apply]
  · simp [hm,ZeroMinusSeries.zeroTerm]

/-- The original zero mass sum and the full lattice zero patterns are identical. -/
lemma zero_term {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d : ℝ)
    (n : DyadicSeries.Scale) (r : ℕ+) :
    PhysicalZeroSum.term χ T d n r.val=
      (∑'m,FiniteFrequencyWindow.zero (positiveTerm χ T d n false r) m)+
      (∑'m,FiniteFrequencyWindow.zero (positiveTerm χ T d n true r) m) := by
  let : NeZero r.val := ⟨r.ne_zero⟩
  change PhysicalZeroSum.term χ T d n r.val=
    (∑'m,FiniteFrequencyWindow.zero (ActualFrequencyTruncation.term (r := r.val) χ T d n false) m)+
    (∑'m,FiniteFrequencyWindow.zero (ActualFrequencyTruncation.term (r := r.val) χ T d n true) m)
  rw [← ZeroPlusSeries.frequencyEquiv.tsum_eq,← ZeroMinusSeries.frequencyEquiv.tsum_eq]
  simp only [zero_plus_equiv,zero_minus_equiv,tsum_div_const]
  simp only [PhysicalZeroSum.term,dite_eq_right r.ne_zero]
  ring

end DirichletWeylBound.PhysicalPoissonTerms
