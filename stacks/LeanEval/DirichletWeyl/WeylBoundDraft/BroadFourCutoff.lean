module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BroadIntegerCutoff
public import LeanEval.DirichletWeyl.WeylBoundDraft.PositiveFourCutoff

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Real Set
open scoped ContDiff
namespace DirichletWeylBound.BroadFourCutoff
open ProductMellin

def value (N : Fin 4 → ℕ) (x : Space 4) : ℝ := ∏i,BroadIntegerCutoff.scalar (N i) (x i)

lemma smooth (N : Fin 4 → ℕ) : ContDiff ℝ ∞ (value N) :=
  contDiff_prod (fun i _ => (BroadIntegerCutoff.smooth (N i)).comp (contDiff_coordinate i))

lemma nonneg (N : Fin 4 → ℕ) (x : Space 4) : 0≤value N x :=
  Finset.prod_nonneg (fun i _ => BroadIntegerCutoff.nonneg (N i) (x i))

lemma le_one (N : Fin 4 → ℕ) (x : Space 4) : value N x≤1 :=
  Finset.prod_le_one₀ (fun i _ => BroadIntegerCutoff.nonneg (N i) (x i))
    (fun i _ => BroadIntegerCutoff.le_one (N i) (x i))

lemma original_le (N : Fin 4 → ℕ) (x : Space 4) : PositiveFourCutoff.value N x≤value N x := by
  apply Finset.prod_le_prod₀
  · intro i _;exact PositiveIntegerCutoff.nonneg (N i) (x i)
  · intro i _;exact BroadIntegerCutoff.original_le (N i) (x i)

lemma support (N : Fin 4 → ℕ) : Function.support (value N)⊆
    box (fun _=>1/2) (fun i=>2*((N i:ℝ)+1)) := by
  intro x hx i
  exact BroadIntegerCutoff.support (N i) ((Finset.prod_ne_zero_iff.mp hx) i (Finset.mem_univ i))

lemma compact (N : Fin 4 → ℕ) : HasCompactSupport (value N) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_box _ _) (support N)

/-- Exact bounded original upper-boundary correction; no arithmetic projection is used. -/
def error (N : Fin 4 → ℕ) (x : Space 4) : ℝ := value N x-PositiveFourCutoff.value N x

lemma error_nonneg (N : Fin 4 → ℕ) (x : Space 4) : 0≤error N x := sub_nonneg.mpr (original_le N x)

lemma error_le_one (N : Fin 4 → ℕ) (x : Space 4) : error N x≤1 := by
  have hp : 0≤PositiveFourCutoff.value N x := Finset.prod_nonneg (fun i _=>PositiveIntegerCutoff.nonneg _ _)
  exact (sub_le_self _ hp).trans (le_one N x)

lemma error_zero {N : Fin 4 → ℕ} {x : Space 4} (hx : ∀i,x i≤N i) : error N x=0 := by
  have he : value N x=PositiveFourCutoff.value N x :=
    Finset.prod_congr rfl (fun i _=>BroadIntegerCutoff.eq_original (hx i))
  exact sub_eq_zero.mpr he

lemma error_support {N : Fin 4 → ℕ} {x : Space 4} (hx : error N x≠0) : ∃i,(N i:ℝ)<x i := by
  by_contra h
  push Not at h
  exact hx (error_zero h)

lemma smooth_error (N : Fin 4 → ℕ) : ContDiff ℝ ∞ (error N) :=
  (smooth N).sub (PositiveFourCutoff.smooth N)

lemma support_error (N : Fin 4 → ℕ) : Function.support (error N)⊆Function.support (value N) := by
  intro x hx he
  have hp : 0≤PositiveFourCutoff.value N x := Finset.prod_nonneg (fun i _=>PositiveIntegerCutoff.nonneg _ _)
  have hh := original_le N x
  rw [he] at hh
  have hz : PositiveFourCutoff.value N x=0 := le_antisymm hh hp
  exact hx (by simp [error,he,hz])

lemma compact_error (N : Fin 4 → ℕ) : HasCompactSupport (error N) :=
  (compact N).mono (support_error N)

lemma split (N : Fin 4 → ℕ) (x : Space 4) : PositiveFourCutoff.value N x=value N x-error N x := by
  unfold error
  ring

end DirichletWeylBound.BroadFourCutoff
