module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalLowPlusGram
public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteWeightedCubicSeries

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalLowPlusFinite
open Real Complex MeasureTheory Set OriginalKLLowTest
open scoped ComplexConjugate

/-- The unchanged finite Fricke character twist. -/
def amplitude {q : ℕ} (χ : DirichletCharacter ℂ q) {κ : Type*}
    (a : κ→ℂ) (n : κ→ℕ) (i : κ) : ℂ := a i*conj (χ (n i:ZMod q))

/-- Exact diagonal, retaining repeated indices and character values at nonunits. -/
def diagonal (T : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) {κ : Type*}
    (s : Finset κ) (a : κ→ℂ) (n : κ→ℕ) : ℂ :=
  ∑j∈s,∑i∈s,conj (amplitude χ a n j)*amplitude χ a n i*
    (if n i=n j then (HyperbolicSeedDiagonal.mass (seed T):ℂ) else 0)

/-- The full finite twisted modulus summand with every cross-index term. -/
def modulus (T : ℝ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {κ : Type*}
    (s : Finset κ) (a : κ→ℂ) (n : κ→ℕ) (r : ℕ+) : ℂ :=
  ∑j∈s,∑i∈s,conj (amplitude χ a n j)*amplitude χ a n i*OriginalLowPlusTerm.term T χ (n i) (n j) r

/-- The literal finite transformed trace, with its genuine collision-sensitive diagonal. -/
def trace (T : ℝ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {κ : Type*}
    (s : Finset κ) (a : κ→ℂ) (n : κ→ℕ) : ℝ :=
  (diagonal T χ s a n).re+(∑'r:ℕ+,modulus T χ s a n r).re

/-- Finite amplitudes preserve absolute convergence of the entire transformed modulus series. -/
theorem summable_norm (T : ℝ) (hT : 0<T) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {κ : Type*} (s : Finset κ) (a : κ→ℂ) (n : κ→ℕ)
    (hn : ∀i∈s,0<n i) : Summable (fun r:ℕ+ => ‖modulus T χ s a n r‖) := by
  have hi (j:κ) (hj:j∈s) := FiniteWeightedCubicSeries.summable_norm s
    (amplitude χ a n) (fun i => OriginalLowPlusTerm.term T χ (n i) (n j))
    (fun i hi => OriginalLowPlusTerm.summable_norm T hT χ (n i) (n j) (hn i hi) (hn j hj))
  have H := FiniteWeightedCubicSeries.summable_norm s (fun j => conj (amplitude χ a n j))
    (fun j r => ∑i∈s,amplitude χ a n i*OriginalLowPlusTerm.term T χ (n i) (n j) r) hi
  simpa only [modulus,Finset.mul_sum,mul_assoc] using H

/-- The genuine full Gram geometry equals diagonal plus the absolutely convergent transformed sum. -/
theorem geometry_eq (T : ℝ) (hT : 0<T) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {κ : Type*} (s : Finset κ) (a : κ→ℂ) (n : κ→ℕ)
    (hn : ∀i,0<n i) :
    OriginalNoncompactFiniteVector.geometry χ s (amplitude χ a n) n (seed T)=trace T χ s a n := by
  have hs (j i:κ) : Summable (fun r:ℕ+ => conj (amplitude χ a n j)*amplitude χ a n i*
      OriginalLowPlusTerm.term T χ (n i) (n j) r) :=
    (OriginalLowPlusTerm.summable_norm T hT χ (n i) (n j) (hn i) (hn j)).of_norm.mul_left _
  have hj (j:κ) : Summable (fun r:ℕ+ => ∑i∈s,conj (amplitude χ a n j)*amplitude χ a n i*
      OriginalLowPlusTerm.term T χ (n i) (n j) r) :=
    (hasSum_sum (fun i _ => (hs j i).hasSum)).summable
  unfold OriginalNoncompactFiniteVector.geometry trace diagonal modulus
  rw [←Complex.add_re]
  congr 1
  simp_rw [OriginalLowPlusGram.gramLimit_eq T hT χ _ _ (hn _) (hn _),OriginalLowPlusGram.value,
    mul_add,Finset.sum_add_distrib]
  congr 1
  rw [Summable.tsum_finsetSum (fun j _ => hj j)]
  apply Finset.sum_congr rfl
  intro j hj'
  rw [Summable.tsum_finsetSum (fun i _ => hs j i)]
  simp only [tsum_mul_left]

/-- The actual noncompact twisted vector has precisely the literal transformed trace norm. -/
theorem norm_sq (T : ℝ) (hT : 0<T) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {κ : Type*} (s : Finset κ) (a : κ→ℂ) (n : κ→ℕ)
    (hn : ∀i,0<n i) : ‖OriginalLowTestHilbert.vector T hT χ s a n hn‖^2=trace T χ s a n := by
  rw [OriginalLowTestHilbert.norm_sq T hT χ s a n hn]
  exact geometry_eq T hT χ s a n hn

end DirichletWeylBound.OriginalLowPlusFinite
