module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteOriginalPoisson
public import LeanEval.DirichletWeyl.WeylBoundDraft.PhysicalPoissonBridge
public import LeanEval.DirichletWeyl.WeylBoundDraft.TruncatedFullOffDiagonal

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalPhysicalBridge
open Complex Real PhysicalDyadicIndices
open ZeroDyadicAssembly (primal modulus moduli)

/-- Exact fixed-d identification with the original physical seven- and four-index sums. -/
theorem fixed_approximation_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {T : ℝ} (hT : 0<T) (d : ℕ) (hd : 0<d) (N : ℕ) (S : Finset Base) :
    (∑v∈zeros S,∑r∈moduli q (modulus v),
      (DyadicPartition.window (((q*r:ℕ):ℝ)/modulus v):ℂ)*
        (FiniteOriginalPoisson.approximationTerm N χ T d (primal v) r false+
         FiniteOriginalPoisson.approximationTerm N χ T d (primal v) r true))=
      ActualPlusPhysicalSum.original χ T d (blocks N S)+
      ActualMinusPhysicalSum.original χ T d (blocks N S)+PhysicalZeroSum.original χ T d (zeros S) := by
  rw [PhysicalPoissonBridge.assembly_eq χ hT (by exact_mod_cast hd),sum_zeros]
  apply Finset.sum_congr rfl
  intro p hp
  simp only [PhysicalPoissonTerms.zeroEncode_primal,PhysicalPoissonTerms.zeroEncode_modulus,
    PhysicalPoissonBridge.weighted]
  apply Finset.sum_congr rfl
  intro r hr
  unfold FiniteOriginalPoisson.approximationTerm PhysicalModulusWindow.extend
  split_ifs
  · simp
  · rfl

/-- The genuine finite outer approximation equals the fully assembled physical off-diagonal. -/
theorem approximation_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {T : ℝ} (hT : 0<T) (D N : ℕ) (S : ℕ → Finset Base) :
    FiniteOriginalPoisson.approximation N χ T D (fun d => zeros (S d))=
      TruncatedFullOffDiagonal.value χ T D (fun d => blocks N (S d)) (fun d => zeros (S d)) := by
  unfold FiniteOriginalPoisson.approximation FinitePoissonSum.total TruncatedFullOffDiagonal.value
    TruncatedNonzeroOffDiagonal.value TruncatedZeroOffDiagonal.value
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  split_ifs with hc
  · rw [fixed_approximation_eq χ hT d (Finset.mem_Icc.mp hd).1]
    ring
  · simp

end DirichletWeylBound.OriginalPhysicalBridge
