module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PositiveIntegerCutoff
public import LeanEval.DirichletWeyl.WeylBoundDraft.DyadicPartition

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Real Set
open scoped ContDiff
namespace DirichletWeylBound.BroadIntegerCutoff

/-- Broad smooth replacement of the exact integer prefix; its upper transition has scale N+1. -/
def scalar (N : ℕ) (x : ℝ) : ℝ :=
  Real.smoothTransition (2*x-1)*DyadicPartition.cutoff (x/((N:ℝ)+1))

lemma smooth (N : ℕ) : ContDiff ℝ ∞ (scalar N) := by
  unfold scalar DyadicPartition.cutoff
  exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

lemma nonneg (N : ℕ) (x : ℝ) : 0≤scalar N x :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

lemma le_one (N : ℕ) (x : ℝ) : scalar N x≤1 := by
  have h := mul_le_mul (Real.smoothTransition.le_one (2*x-1))
    (Real.smoothTransition.le_one (2-x/((N:ℝ)+1)))
    (Real.smoothTransition.nonneg _) zero_le_one
  simpa only [scalar,DyadicPartition.cutoff,one_mul] using h

lemma support (N : ℕ) : Function.support (scalar N)⊆Icc (1/2:ℝ) (2*((N:ℝ)+1)) := by
  intro x hx
  constructor
  · by_contra h
    exact hx (by rw [scalar,Real.smoothTransition.zero_of_nonpos (by linarith),zero_mul])
  · by_contra h
    have hx' : 2≤x/((N:ℝ)+1) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    exact hx (by rw [scalar,DyadicPartition.cutoff_zero hx',mul_zero])

lemma compact (N : ℕ) : HasCompactSupport (scalar N) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc (support N)

/-- The two literal real cutoffs coincide throughout the entire original interior. -/
lemma eq_original {N : ℕ} {x : ℝ} (hx : x≤N) : scalar N x=PositiveIntegerCutoff.scalar N x := by
  rw [scalar,PositiveIntegerCutoff.scalar,Real.smoothTransition.one_of_one_le (by linarith : 1≤(N:ℝ)+1-x),
    DyadicPartition.cutoff_one ((div_le_one (by positivity : 0<(N:ℝ)+1)).mpr (by linarith))]

/-- The original cutoff is pointwise bounded by its broad replacement. -/
lemma original_le (N : ℕ) (x : ℝ) : PositiveIntegerCutoff.scalar N x≤scalar N x := by
  by_cases hx : x≤(N:ℝ)+1
  · rw [scalar,DyadicPartition.cutoff_one ((div_le_one (by positivity : 0<(N:ℝ)+1)).mpr hx),mul_one]
    exact mul_le_of_le_one_right (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
  · rw [PositiveIntegerCutoff.scalar,Real.smoothTransition.zero_of_nonpos (by linarith : (N:ℝ)+1-x≤0),mul_zero]
    exact nonneg N x

/-- Literal nonnegative annulus correction. -/
def error (N : ℕ) (x : ℝ) : ℝ := scalar N x-PositiveIntegerCutoff.scalar N x

lemma error_nonneg (N : ℕ) (x : ℝ) : 0≤error N x := sub_nonneg.mpr (original_le N x)
lemma error_le_one (N : ℕ) (x : ℝ) : error N x≤1 :=
  (sub_le_self _ (PositiveIntegerCutoff.nonneg N x)).trans (le_one N x)

lemma error_zero {N : ℕ} {x : ℝ} (hx : x≤N) : error N x=0 := by
  rw [error,eq_original hx,sub_self]

/-- At every original positive integer, the correction vanishes before the actual high tail. -/
lemma sample_error (N : ℕ) (k : ℕ+) : error N k=if k.val≤N then 0 else scalar N k := by
  by_cases hk : k.val≤N
  · rw [ite_eq_left hk,error_zero (by exact_mod_cast hk)]
  · rw [ite_eq_right hk,error,PositiveIntegerCutoff.sample,ite_eq_right hk,sub_zero]

end DirichletWeylBound.BroadIntegerCutoff
