module

public import LeanEval.DirichletWeyl.WeylBoundDraft.UncutPrimalTerms
public import LeanEval.DirichletWeyl.WeylBoundDraft.FrequencyPoissonConsumer

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PositivePrimalPoisson
open Complex CoupledPoissonWeight MultidimensionalPoisson KloostermanPoisson UncutPrimalTerms

lemma integerPoint_injective : Function.Injective integerPoint := by
  intro n m h
  funext i
  have hi := congrFun h i
  simp only [integerPoint] at hi
  exact_mod_cast hi

lemma integerPoint_range {m : Fin 3 → ℤ} (hm : ∀i,0<m i) : m∈Set.range integerPoint := by
  let n : Fin 3 → ℕ+ := fun i => ⟨(m i).toNat,by have := hm i;omega⟩
  refine ⟨n,?_⟩
  funext i
  change ((m i).toNat:ℤ)=m i
  exact Int.toNat_of_nonneg (hm i).le

/-- Original sampled spatial term for either sign, including the external modulus denominator. -/
def sample {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (T d : ℝ) (s : DyadicSeries.Scale) (b : Bool) (m : Fin 3 → ℤ) : ℂ :=
  if b then PrimalNaturalBlock.minusTerm (r:=r) χ T d s m
  else PrimalNaturalBlock.plusTerm (r:=r) χ T d s m

lemma sample_zero_off_box {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (T d : ℝ) (s : DyadicSeries.Scale) (b : Bool) {m : Fin 3 → ℤ} (hm : m∉PrimalBlockSupport.box s) :
    sample (r:=r) χ T d s b m=0 := by
  have hz := PrimalBlockSupport.weights_zero_off_box χ T d ((q*r:ℕ):ℝ) s hm
  cases b <;> simp only [sample,Bool.false_eq_true,ite_false,ite_true,PrimalNaturalBlock.plusTerm,
    PrimalNaturalBlock.minusTerm,hz.1,hz.2,mul_zero,zero_div]

/-- Positive-primal reindexing is justified by actual dyadic support, not a formal tsum shortcut. -/
lemma positive_sum {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (T d : ℝ) (s : DyadicSeries.Scale) (b : Bool) :
    (∑'n : Fin 3 → ℕ+,sample (r:=r) χ T d s b (integerPoint n))=
      ∑'m : Fin 3 → ℤ,sample (r:=r) χ T d s b m := by
  apply integerPoint_injective.tsum_eq
  intro m hm
  apply integerPoint_range
  have hbox : m∈PrimalBlockSupport.box s := by
    by_contra hbox
    exact hm (sample_zero_off_box χ T d s b hbox)
  intro i
  have hi := (PrimalBlockSupport.mem_box.mp hbox i).1
  have hp : (0:ℝ)<m i := zero_lt_one.trans_le hi
  exact_mod_cast hp

/-- Exact original spatial Poisson expression, retaining both signs and all Fourier zero patterns. -/
lemma sum_sample_eq_original {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (T d : ℝ) (s : DyadicSeries.Scale) (b : Bool) :
    (∑'n : Fin 3 → ℕ+,sample (r:=r) χ T d s b (integerPoint n))=
      FrequencyPoissonConsumer.original (r:=r) χ T d s b := by
  rw [positive_sum]
  cases b <;> simp only [sample,Bool.false_eq_true,ite_false,ite_true,
    PrimalNaturalBlock.plusTerm,PrimalNaturalBlock.minusTerm,FrequencyPoissonConsumer.original,tsum_div_const]

lemma refined_sample {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (T : ℝ) (d : ℕ+) (s : DyadicSeries.Scale) (b : Bool) (n : Fin 3 → ℕ+) :
    (DyadicPoisson.value s (point n):ℂ)*term (r:=r) χ T b (d,n)=
      if d.val.Coprime q then (PrimalOuterDecay.coefficient d.val:ℂ)*
        sample (r:=r) χ T d s b (integerPoint n) else 0 := by
  cases b
  · exact plus_sample (r:=r) χ T s (d,n)
  · exact minus_sample (r:=r) χ T s (d,n)

lemma sum_refined_eq_original {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (T : ℝ) (d : ℕ+) (s : DyadicSeries.Scale) (b : Bool) :
    (∑'n : Fin 3 → ℕ+,(DyadicPoisson.value s (point n):ℂ)*term (r:=r) χ T b (d,n))=
      if d.val.Coprime q then (PrimalOuterDecay.coefficient d.val:ℂ)*
        FrequencyPoissonConsumer.original (r:=r) χ T d s b else 0 := by
  simp_rw [refined_sample]
  split_ifs
  · rw [tsum_mul_left,sum_sample_eq_original]
  · simp only [tsum_zero]

end DirichletWeylBound.PositivePrimalPoisson
