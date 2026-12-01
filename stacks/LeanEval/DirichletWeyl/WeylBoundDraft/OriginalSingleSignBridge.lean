module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteSingleSignPoisson
public import LeanEval.DirichletWeyl.WeylBoundDraft.TruncatedSingleSign
public import LeanEval.DirichletWeyl.WeylBoundDraft.PhysicalPoissonBridge

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalSingleSignBridge
open Complex Real PhysicalDyadicIndices PhysicalPoissonTerms PhysicalPoissonBridge
open ZeroDyadicAssembly (primal modulus moduli)

/-- Genuine one-sign nonzero physical assembly equals the finite lattice-frequency window. -/
theorem nonzero_sum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {T d : ℝ}
    (hT : 0<T) (hd : 0<d) (N : ℕ) (S : Finset Base) (b : Bool) :
    TruncatedSingleSign.nonzero χ T d (blocks N S) b=
      ∑p∈S,weighted q p (fun r => FiniteFrequencyWindow.dyadic N (positiveTerm χ T d p.1 b r)) := by
  cases b
  · exact plus_sum χ hT hd N S
  · exact minus_sum χ hT hd N S

/-- Every genuine zero-coordinate pattern occurs once for the chosen sign. -/
theorem zero_sum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d : ℝ)
    (S : Finset Base) (b : Bool) :
    PhysicalSingleSignZero.original χ T d (zeros S) b=
      ∑p∈S,weighted q p (fun r => ∑'m,FiniteFrequencyWindow.zero (positiveTerm χ T d p.1 b r) m) := by
  rw [PhysicalSingleSignZero.original,sum_zeros]
  apply Finset.sum_congr rfl
  intro p _
  simp only [zeroEncode_primal,zeroEncode_modulus,weighted]
  apply Finset.sum_congr rfl
  intro r _
  by_cases hr : r=0
  · simp [hr,PhysicalSingleSignZero.term,PhysicalModulusWindow.extend]
  · simp only [PhysicalModulusWindow.extend,dite_eq_right hr]
    exact congrArg (fun z : ℂ => (DyadicPartition.window (((q*r:ℕ):ℝ)/(2:ℝ)^p.2):ℂ)*z)
      (PhysicalSingleSignZero.term_eq χ T d p.1 b ⟨r,Nat.pos_of_ne_zero hr⟩)

/-- Exact single-sign physical assembly, retaining all octants and all zero patterns. -/
theorem assembly_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {T d : ℝ}
    (hT : 0<T) (hd : 0<d) (N : ℕ) (S : Finset Base) (b : Bool) :
    TruncatedSingleSign.physical χ T d (blocks N S) (zeros S) b=
      ∑p∈S,weighted q p (fun r =>
        (∑'m,FiniteFrequencyWindow.zero (positiveTerm χ T d p.1 b r) m)+
          FiniteFrequencyWindow.dyadic N (positiveTerm χ T d p.1 b r)) := by
  rw [TruncatedSingleSign.physical,nonzero_sum χ hT hd,zero_sum]
  simp only [weighted_add,Finset.sum_add_distrib]
  ring

/-- Exact fixed-d bridge from the actual one-sign Fourier approximation to physical sums. -/
theorem fixed_approximation_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {T : ℝ} (hT : 0<T) (d : ℕ) (hd : 0<d) (N : ℕ) (S : Finset Base) (b : Bool) :
    (∑v∈zeros S,∑r∈moduli q (modulus v),
      (DyadicPartition.window (((q*r:ℕ):ℝ)/modulus v):ℂ)*
        FiniteOriginalPoisson.approximationTerm N χ T d (primal v) r b)=
      TruncatedSingleSign.physical χ T d (blocks N S) (zeros S) b := by
  rw [assembly_eq χ hT (by exact_mod_cast hd),sum_zeros]
  apply Finset.sum_congr rfl
  intro p _
  simp only [zeroEncode_primal,zeroEncode_modulus,weighted]
  apply Finset.sum_congr rfl
  intro r _
  unfold FiniteOriginalPoisson.approximationTerm PhysicalModulusWindow.extend
  split_ifs
  · simp
  · rfl

/-- The original finite outer coefficient and masks are unchanged in the one-sign bridge. -/
theorem approximation_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {T : ℝ} (hT : 0<T) (D N : ℕ) (S : ℕ → Finset Base) (b : Bool) :
    FiniteSingleSignPoisson.approximation N χ T D (fun d => zeros (S d)) b=
      TruncatedSingleSign.value χ T D (fun d => blocks N (S d)) (fun d => zeros (S d)) b := by
  rw [FiniteSingleSignPoisson.approximation,FiniteSingleSignSum.total_eq]
  unfold TruncatedSingleSign.value
  apply Finset.sum_congr rfl
  intro d hd
  split_ifs
  · rw [fixed_approximation_eq χ hT d (Finset.mem_Icc.mp hd).1]
  · rfl

end DirichletWeylBound.OriginalSingleSignBridge
