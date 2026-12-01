module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOddVectorBounds

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaOddVectorGap
open UpperHalfPlane Set TernaryThetaOddDiscriminant TernaryThetaOddCosetArithmetic
open TernaryThetaOddVectorKernel TernaryThetaMajorant

/-- An explicit positive Euclidean separation for every nonzero actual dual point. -/
def gap (N : ℕ) : ℝ := 1/(6*(N:ℝ))

lemma gap_pos (N : ℕ) [NeZero N] : 0<gap N := by
  have hN : (0:ℝ)<N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  unfold gap
  positivity

lemma parameter_gap (N : ℕ) [NeZero N] (v : Fin 3→ℤ) (hv : v≠0) :
    gap N≤‖realParameter N v‖ := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  have hi' : v i≠0 := hi
  have hi1 : (1:ℝ)≤|(v i:ℝ)| := by exact_mod_cast Int.one_le_abs hi'
  have hN : (1:ℝ)≤N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hnp : (0:ℝ)<N := by positivity
  have hn := norm_nonneg (realParameter N v)
  have hNN := mul_le_mul_of_nonneg_right hN hn
  apply (div_le_iff₀ (show 0<6*(N:ℝ) by positivity)).mpr
  have hh := norm_le_pi_norm (realParameter N v) i
  rw [congrFun (realParameter_formula N v) i] at hh
  fin_cases i
  · change (1:ℝ)≤|(v 0:ℝ)| at hi1
    change ‖(v 0:ℝ)/6‖≤_ at hh
    rw [norm_div,Real.norm_eq_abs,show ‖(6:ℝ)‖=6 by norm_num] at hh
    nlinarith
  · change (1:ℝ)≤|(v 1:ℝ)| at hi1
    change ‖(v 1:ℝ)/(N:ℝ)‖≤_ at hh
    rw [norm_div,Real.norm_eq_abs,Real.norm_of_nonneg hnp.le] at hh
    have h := (div_le_iff₀ hnp).mp hh
    nlinarith
  · change (1:ℝ)≤|(v 2:ℝ)| at hi1
    change ‖(v 2:ℝ)‖≤_ at hh
    rw [Real.norm_eq_abs] at hh
    nlinarith

lemma point_gap (N : ℕ) [NeZero N] (r : Residues N) (w : Fin 3→ℤ)
    (hw : point N r w≠0) : gap N≤‖point N r w‖ := by
  apply parameter_gap
  intro h
  apply hw
  change realParameter N (representative N r+scale N w)=0
  rw [h,realParameter_formula]
  simp

lemma compact_majorant_gap (N : ℕ) [NeZero N] {K : Set ℍ} (hK : IsCompact K) :
    ∃a : ℝ,0<a ∧ ∀z∈K,∀r : Residues N,∀w : Fin 3→ℤ,
      point N r w≠0 → a≤majorant z (point N r w) := by
  obtain ⟨c,hc,h⟩ := TernaryThetaCoercivity.compact_lower hK
  refine ⟨c*(gap N)^2,by positivity [gap_pos N],?_⟩
  intro z hz r w hw
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (gap_pos N).le (point_gap N r w hw) 2) hc.le).trans (h z hz _)

end DirichletWeylBound.TernaryThetaOddVectorGap
