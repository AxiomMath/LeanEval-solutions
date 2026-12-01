module
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaCosetKernel
import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaCosetRegularity

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.ParitySelectedPointGap
open UpperHalfPlane Set TernaryGaussianLattice TernaryThetaCosetKernel TernaryThetaMajorant

lemma real_gap (v : Fin 3 → ℤ) (hv : real v≠0) : 1≤‖real v‖ := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  have hi' : v i≠0 := by
    intro h
    apply hi
    change (v i:ℝ)=0
    simp [h]
  have h1 : (1:ℝ)≤|(v i:ℝ)| := by exact_mod_cast Int.one_le_abs hi'
  exact h1.trans (by simpa [real,Real.norm_eq_abs] using norm_le_pi_norm (real v) i)

/-- The actual zero-coset lattice consists of integral points; every nonzero point has norm at least one. -/
lemma point_gap (N : ℕ) [NeZero N] (w : Fin 3 → ℤ) (hw : point N 0 w≠0) : 1≤‖point N 0 w‖ := by
  rw [TernaryThetaCosetRegularity.point_zero] at hw ⊢
  exact real_gap _ hw

lemma compact_majorant_gap (N : ℕ) [NeZero N] {K : Set ℍ} (hK : IsCompact K) :
    ∃a : ℝ,0<a ∧ ∀z∈K,∀w : Fin 3→ℤ,point N 0 w≠0 → a≤majorant z (point N 0 w) := by
  obtain ⟨c,hc,h⟩ := TernaryThetaCoercivity.compact_lower hK
  refine ⟨c,hc,?_⟩
  intro z hz w hw
  have hg := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) (point_gap N w hw) 2
  have hh := mul_le_mul_of_nonneg_left hg hc.le
  norm_num at hh
  exact hh.trans (h z hz _)

end DirichletWeylBound.ParitySelectedPointGap
