module

public import LeanEval.DirichletWeyl.WeylBoundDraft.DyadicPartition
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierShellCutoff

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.CarrierDyadicPartition

/-- Actual smooth even cutoff, equal to one on [-1,1] and zero outside [-2,2]. -/
def cutoff (v : ℝ) : ℂ := (DyadicPartition.cutoff v+DyadicPartition.cutoff (-v)-1:ℝ)

def window (v : ℝ) : ℂ := cutoff v-cutoff (2*v)

def radius (R : ℝ) (n : ℕ) : ℝ := 2*R*2^n

def piece (R : ℝ) (n : ℕ) (v : ℝ) : ℂ := window (v/radius R n)

lemma smooth_cutoff : ContDiff ℝ ∞ cutoff := by
  have h : ContDiff ℝ ∞ DyadicPartition.cutoff :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  exact Complex.ofRealCLM.contDiff.comp ((h.add (h.comp contDiff_id.neg)).sub contDiff_const)

lemma smooth_window : ContDiff ℝ ∞ window :=
  smooth_cutoff.sub (smooth_cutoff.comp (contDiff_const.mul contDiff_id))

lemma cutoff_one {v : ℝ} (hv : |v|≤1) : cutoff v=1 := by
  obtain ⟨hl,hu⟩ := abs_le.mp hv
  simp [cutoff,DyadicPartition.cutoff_one hu,DyadicPartition.cutoff_one (show -v≤1 by linarith)]

lemma cutoff_zero {v : ℝ} (hv : 2≤|v|) : cutoff v=0 := by
  rcases le_abs.mp hv with h|h
  · simp [cutoff,DyadicPartition.cutoff_zero h,DyadicPartition.cutoff_one (show -v≤1 by linarith)]
  · simp [cutoff,DyadicPartition.cutoff_one (show v≤1 by linarith),
      DyadicPartition.cutoff_zero (show 2≤-v by linarith)]

lemma window_zero_low {v : ℝ} (hv : |v|≤1/2) : window v=0 := by
  rw [window,cutoff_one (by linarith),cutoff_one,sub_self]
  rw [abs_mul]
  norm_num
  linarith

lemma window_zero_high {v : ℝ} (hv : 2≤|v|) : window v=0 := by
  rw [window,cutoff_zero hv,cutoff_zero,sub_self]
  rw [abs_mul]
  norm_num
  linarith

lemma support_window : Function.support window⊆Icc (-2:ℝ) 2 := by
  intro v hv
  apply abs_le.mp
  by_contra hn
  exact hv (window_zero_high (le_of_not_ge hn))

lemma tsupport_window_inner : ∀v∈tsupport window,(1/2:ℝ)≤|v| := by
  apply closure_minimal _ (isClosed_le continuous_const continuous_abs)
  intro v hv
  by_contra hn
  exact hv (window_zero_low (le_of_not_ge hn))

lemma piece_difference {R : ℝ} (hR : 0<R) (n : ℕ) (v : ℝ) :
    piece R n v=cutoff (v/(R*2^(n+1)))-cutoff (v/(R*2^n)) := by
  unfold piece window radius
  congr 1
  · congr 1
    rw [pow_succ]
    ring
  · congr 1
    field_simp

/-- Exact finite dyadic telescoping before taking any integral or bound. -/
lemma sum_range_piece {R : ℝ} (hR : 0<R) (N : ℕ) (v : ℝ) :
    (∑n∈Finset.range N,piece R n v)=cutoff (v/(R*2^N))-cutoff (v/R) := by
  simp_rw [piece_difference hR]
  simpa using Finset.sum_range_sub (fun n => cutoff (v/(R*2^n))) N

/-- A finite actual partition of the compact exterior of a core cutoff. -/
lemma compact_partition {R δ : ℝ} (hR : 0<R) (N : ℕ) (hN : δ≤R*2^N)
    (ψ : ℝ → ℂ) (hs : Function.support ψ⊆Icc (-δ) δ) (v : ℝ) :
    ψ v*(1-cutoff (v/R))=∑n∈Finset.range N,ψ v*piece R n v := by
  rw [←Finset.mul_sum,sum_range_piece hR]
  by_cases hv : ψ v=0
  · simp [hv]
  · have hb : |v|≤δ := abs_le.mpr (hs hv)
    have hc : |v/(R*2^N)|≤1 := by
      rw [abs_div,abs_of_pos (by positivity : 0<R*2^N)]
      exact (div_le_one (by positivity : 0<R*2^N)).mpr (hb.trans hN)
    rw [cutoff_one hc]

/-- Shells larger than twice the fixed outer radius vanish as literal functions. -/
lemma large_piece_zero {R δ : ℝ} (hR : 0<R) (n : ℕ) (hn : 2*δ≤radius R n)
    (ψ : ℝ → ℂ) (hs : Function.support ψ⊆Icc (-δ) δ) :
    (fun v => ψ v*piece R n v)=0 := by
  funext v
  by_cases hv : ψ v=0
  · simp [hv]
  · have hb : |v|≤δ := abs_le.mpr (hs hv)
    have hr : 0<radius R n := by unfold radius;positivity
    have hc : |v/radius R n|≤1/2 := by
      rw [abs_div,abs_of_pos hr]
      apply (div_le_iff₀ hr).mpr
      linarith
    simp [piece,window_zero_low hc]

end DirichletWeylBound.CarrierDyadicPartition
