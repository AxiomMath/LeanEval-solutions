module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalLowPlusTerm
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalLowTestHilbert

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalLowPlusGram
open Real Complex MeasureTheory Set Filter OriginalKLLowTest
open scoped ComplexConjugate Topology

/-- Exact positive-index trace kernel: the original diagonal mass and full transformed series. -/
def value (T : ℝ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n m : ℕ) : ℂ :=
  (if n=m then (HyperbolicSeedDiagonal.mass (seed T):ℂ) else 0)+
    ∑'r:ℕ+,OriginalLowPlusTerm.term T χ n m r

/-- The genuine original Gram limit is exactly its literal plus-transform expansion. -/
theorem gramLimit_eq (T : ℝ) (hT : 0<T) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (n m : ℕ) (hn : 0<n) (hm : 0<m) :
    OriginalMixedGramLimit.gramLimit χ n m (seed T)=value T χ n m := by
  simp only [OriginalMixedGramLimit.gramLimit,value,OriginalLowPlusTerm.term_eq T hT χ n m hn hm]

/-- Actual noncompact Poincare pair Gram, with the original order m in the left inner-product slot. -/
theorem inner_eq (T : ℝ) (hT : 0<T) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (n m : ℕ) (hn : 0<n) (hm : 0<m) :
    inner ℂ (OriginalNoncompactPoincare.vector χ m hm (seed T) (OriginalLowTestHilbert.continuous_seed T hT))
      (OriginalNoncompactPoincare.vector χ n hn (seed T) (OriginalLowTestHilbert.continuous_seed T hT))=
        value T χ n m := by
  obtain ⟨C,hC,hb⟩ := LowTestSeedExponential.global_bound T hT
  have he := (isometry T hT).1
  rw [seed_eq T hT] at he
  have H := OriginalNoncompactPoincare.inner_eq (profile T hT) (profile T hT).continuous
    (LowTestSeedExponential.integrable_moment T hT) hC hb he χ n m hn hm
  simpa only [←seed_eq T hT,gramLimit_eq T hT χ n m hn hm] using H

/-- Independent spatial cutoffs converge to the same complete transformed pair trace. -/
theorem tendsto_gram (T : ℝ) (hT : 0<T) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (n m : ℕ) (hn : 0<n) (hm : 0<m) :
    Tendsto (fun p:ℕ×ℕ => PoincareGram.gram χ (n:ℤ) (m:ℤ)
      (PoincareBesselScaling.seed n (PositiveSeedApproximation.approximation p.1 (seed T)))
      (PoincareBesselScaling.seed m (PositiveSeedApproximation.approximation p.2 (seed T)))) atTop
      (𝓝 (value T χ n m)) := by
  obtain ⟨C,hC,hb⟩ := LowTestSeedExponential.global_bound T hT
  have he := (isometry T hT).1
  rw [seed_eq T hT] at he
  have H := OriginalMixedGramLimit.tendsto_gram (profile T hT) (profile T hT).continuous
    (LowTestSeedExponential.integrable_moment T hT) hC hb he n m hn hm χ
  simpa only [←seed_eq T hT,gramLimit_eq T hT χ n m hn hm] using H

end DirichletWeylBound.OriginalLowPlusGram
