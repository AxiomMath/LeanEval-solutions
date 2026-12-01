module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PrimalNaturalBlock
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrimalOuterDecay
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrimalPositiveLattice

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.UncutPrimalTerms
open Complex CoupledPoissonWeight MultidimensionalPoisson KloostermanPoisson PrimalPositiveLattice

/-- The three original positive integer arguments. -/
def point (n : Fin 3 → ℕ+) : Space := WithLp.toLp 2 (fun i => (n i:ℝ))

def integerPoint (n : Fin 3 → ℕ+) : Fin 3 → ℤ := fun i => (n i:ℤ)

lemma latticePoint_eq (n : Fin 3 → ℕ+) : latticePoint 3 1 (integerPoint n)=point n := by
  ext i
  simp only [latticePoint_apply,integerPoint,point,one_mul,Int.cast_natCast]

lemma point_one_le (n : Fin 3 → ℕ+) (i : Fin 3) : 1≤point n i := by
  change (1:ℝ)≤(n i:ℝ)
  exact_mod_cast (n i).property

/-- Uncut genuine plus spatial transform, including its exact factor 1/(2i). -/
def plus {q : ℕ} (χ : DirichletCharacter ℂ q) (T d c : ℝ) (n : Fin 3 → ℕ+) : ℂ :=
  CoupledPlusInterior.transform χ T (firstVariable q (point n))
    (secondVariable q d (point n)) (besselArgument c (point n)) /
      ((Real.sqrt (point n 0*point n 1*point n 2):ℂ)*(2*I))

/-- Uncut genuine minus spatial transform and reciprocal cubic square root. -/
def minus {q : ℕ} (χ : DirichletCharacter ℂ q) (T d c : ℝ) (n : Fin 3 → ℕ+) : ℂ :=
  CoupledMinusDecay.transform χ T (firstVariable q (point n))
    (secondVariable q d (point n)) (besselArgument c (point n)) /
      (Real.sqrt (point n 0*point n 1*point n 2):ℂ)

lemma normalized_plus_sample {q : ℕ} (χ : DirichletCharacter ℂ q) (T d c : ℝ)
    (s : DyadicSeries.Scale) (n : Fin 3 → ℕ+) :
    NormalizedDyadicWeight.plus χ T d c s (point n)=
      (DyadicPoisson.value s (point n):ℂ)*plus χ T d c n := by
  have h := CoupledPlusInteriorConsumer.normalized_plus_eq χ T d c s (point n)
  have hI : (2*I:ℂ)≠0 := mul_ne_zero (by norm_num) I_ne_zero
  apply (mul_left_cancel₀ hI)
  rw [h]
  simp only [plus,Complex.ofReal_div]
  field_simp

lemma normalized_minus_sample {q : ℕ} (χ : DirichletCharacter ℂ q) (T d c : ℝ)
    (s : DyadicSeries.Scale) (n : Fin 3 → ℕ+) :
    NormalizedDyadicWeight.minus χ T d c s (point n)=
      (DyadicPoisson.value s (point n):ℂ)*minus χ T d c n := by
  rw [NormalizedNaturalDecay.normalized_minus_eq]
  simp only [minus,Complex.ofReal_div]
  ring

/-- Literal original summand: d coprimality, both character/Kloosterman signs, 1/c,
and the external (1/2)*(4/d) coefficient are all retained. -/
def term {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (T : ℝ) (b : Bool) (v : Index) : ℂ :=
  if v.1.val.Coprime q then (PrimalOuterDecay.coefficient v.1.val:ℂ)*
    (if b then weightMinus (r:=r) χ (frequencyVector (integerPoint v.2))*
      minus χ T v.1 ((q*r:ℕ):ℝ) v.2/((q*r:ℕ):ℂ)
    else weightPlus (r:=r) χ (frequencyVector (integerPoint v.2))*
      plus χ T v.1 ((q*r:ℕ):ℝ) v.2/((q*r:ℕ):ℂ)) else 0

/-- Exact connection to the already formalized sampled plus dyadic block. -/
lemma plus_sample {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (T : ℝ) (s : DyadicSeries.Scale) (v : Index) :
    (DyadicPoisson.value s (point v.2):ℂ)*term (r:=r) χ T false v=
      if v.1.val.Coprime q then (PrimalOuterDecay.coefficient v.1.val:ℂ)*
        PrimalNaturalBlock.plusTerm (r:=r) χ T v.1 s (integerPoint v.2) else 0 := by
  simp only [term,Bool.false_eq_true,ite_false,PrimalNaturalBlock.plusTerm,
    latticePoint_eq,normalized_plus_sample]
  split_ifs <;> ring

lemma minus_sample {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (T : ℝ) (s : DyadicSeries.Scale) (v : Index) :
    (DyadicPoisson.value s (point v.2):ℂ)*term (r:=r) χ T true v=
      if v.1.val.Coprime q then (PrimalOuterDecay.coefficient v.1.val:ℂ)*
        PrimalNaturalBlock.minusTerm (r:=r) χ T v.1 s (integerPoint v.2) else 0 := by
  simp only [term,ite_true,PrimalNaturalBlock.minusTerm,latticePoint_eq,normalized_minus_sample]
  split_ifs <;> ring

lemma norm_spatial_pair_le {q : ℕ} (χ : DirichletCharacter ℂ q) (T d c : ℝ)
    (n : Fin 3 → ℕ+) : ‖plus χ T d c n‖+‖minus χ T d c n‖ ≤
      ‖CoupledPlusInterior.transform χ T (firstVariable q (point n))
        (secondVariable q d (point n)) (besselArgument c (point n))‖+
      ‖CoupledMinusDecay.transform χ T (firstVariable q (point n))
        (secondVariable q d (point n)) (besselArgument c (point n))‖ := by
  have hp : 1≤point n 0*point n 1*point n 2 := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (point_one_le n 0) (point_one_le n 1)) (point_one_le n 2)
  have hs : 1≤Real.sqrt (point n 0*point n 1*point n 2) := Real.one_le_sqrt.mpr hp
  simp only [plus,minus,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),norm_ofNat,norm_I,mul_one]
  apply add_le_add
  · exact div_le_self (norm_nonneg _) (by linarith)
  · exact div_le_self (norm_nonneg _) hs

lemma norm_term_pair_le {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (T : ℝ) (v : Index) :
    ‖term (r:=r) χ T false v‖+‖term (r:=r) χ T true v‖ ≤
      2*(‖plus χ T v.1 ((q*r:ℕ):ℝ) v.2‖+‖minus χ T v.1 ((q*r:ℕ):ℝ) v.2‖) := by
  have hc : (0:ℝ)<(q*r:ℕ) := by exact_mod_cast NeZero.pos (q*r)
  have hd : (1:ℝ)≤v.1 := by exact_mod_cast v.1.property
  have hcoef : PrimalOuterDecay.coefficient v.1.val≤2 := by
    unfold PrimalOuterDecay.coefficient
    have h : (4:ℝ)/(v.1:ℝ)≤4 := div_le_self (by norm_num) hd
    change (1/2:ℝ)*(4/(v.1:ℝ))≤2
    linarith
  simp only [term,Bool.false_eq_true,ite_false,ite_true]
  split_ifs with hv
  · simp only [norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (PrimalOuterDecay.coefficient_nonneg _),Complex.norm_natCast]
    have hp := PrimalBlockSupport.norm_weightPlus_le (r:=r) χ (frequencyVector (integerPoint v.2))
    have hm := PrimalBlockSupport.norm_weightMinus_le (r:=r) χ (frequencyVector (integerPoint v.2))
    calc
      _ ≤ 2*(((q*r:ℕ):ℝ)*‖plus χ T v.1 ((q*r:ℕ):ℝ) v.2‖/((q*r:ℕ):ℝ))+
          2*(((q*r:ℕ):ℝ)*‖minus χ T v.1 ((q*r:ℕ):ℝ) v.2‖/((q*r:ℕ):ℝ)) := by gcongr
      _ = _ := by field_simp
  · simp only [norm_zero,add_zero]
    positivity

end DirichletWeylBound.UncutPrimalTerms
