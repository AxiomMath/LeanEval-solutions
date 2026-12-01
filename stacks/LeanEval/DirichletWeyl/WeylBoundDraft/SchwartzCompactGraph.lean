module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SchwartzCompactCutoff
public import LeanEval.DirichletWeyl.WeylBoundDraft.SchwartzL2Dominated
import Mathlib.Analysis.Calculus.ContDiff.Bounds

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
open Complex Filter MeasureTheory
open scoped Topology ContDiff
namespace DirichletWeylBound.SchwartzCompactGraph
open ScalarSchwartzOperator SchwartzCompactCutoff
open FourierLogLaplacian (D)

/-- A genuine common L² majorant for the fixed derivative order of compact approximants. -/
lemma exists_majorant (k : ℕ) (g : SchwartzMap ℝ ℂ) : ∃ A : ℝ → ℝ,
    MemLp A 2 volume ∧ ∀ n x, ‖jet k (approx g n).val x‖≤A x := by
  obtain ⟨C,hC,hCj⟩ := derivative_bound k
  refine ⟨fun x => ∑ i ∈ Finset.range (k+1), (k.choose i : ℝ)*C*‖jet (k-i) g x‖,?_,?_⟩
  · exact memLp_finsetSum _ (fun i _ => ((jet (k-i) g).memLp 2 volume).norm.const_mul _)
  · intro n x
    rw [jet_apply]
    change ‖iteratedDeriv k (fun y => cut n y*g y) x‖≤_
    have h := norm_iteratedFDeriv_mul_le (cut_smooth n) (g.smooth ⊤) x (n := k) (by simp)
    simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv] at h
    apply h.trans
    apply Finset.sum_le_sum
    intro i hi
    rw [jet_apply]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hCj n i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) x)
        (Nat.cast_nonneg _)) (norm_nonneg _)

/-- Compact smooth approximation in every fixed actual Schwartz derivative L² norm. -/
theorem tendsto_jet (k : ℕ) (g : SchwartzMap ℝ ℂ) :
    Tendsto (fun n => (jet k (approx g n).val).toLp 2 volume) atTop
      (𝓝 ((jet k g).toLp 2 volume)) := by
  obtain ⟨A,hA,hb⟩ := exists_majorant k g
  exact SchwartzL2Dominated.tendsto_toLp _ _ A hA hb
    (fun x => tendsto_const_nhds.congr' ((eventually_jet k g x).mono (fun _ h => h.symm)))

lemma tendsto_function (g : SchwartzMap ℝ ℂ) :
    Tendsto (fun n => (approx g n).val.toLp 2 volume) atTop (𝓝 (g.toLp 2 volume)) :=
  tendsto_jet 0 g

lemma tendsto_second (g : SchwartzMap ℝ ℂ) :
    Tendsto (fun n => (D (D (approx g n).val)).toLp 2 volume) atTop
      (𝓝 ((D (D g)).toLp 2 volume)) := tendsto_jet 2 g

/-- Genuine compact graph approximation for the positive scalar Laplacian. -/
theorem tendsto_lap (c : ℝ) (g : SchwartzMap ℝ ℂ) :
    Tendsto (fun n => image c (approx g n)) atTop (𝓝 ((lap c g).toLp 2 volume)) := by
  simp only [image,toLp_lap]
  exact (tendsto_second g).neg.add ((tendsto_function g).const_smul (c : ℂ))

end DirichletWeylBound.SchwartzCompactGraph
