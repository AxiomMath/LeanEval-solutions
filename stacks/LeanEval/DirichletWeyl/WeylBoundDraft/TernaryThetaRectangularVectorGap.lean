module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRectangularVectorBounds

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaRectangularVectorGap
open UpperHalfPlane Set TernaryThetaRectangularDiscriminant TernaryThetaRectangularCosetArithmetic
open TernaryThetaRectangularVectorKernel TernaryThetaMajorant

/-- Explicit positive separation of nonzero points of the actual rectangular polar dual. -/
def gap (M N : ℕ) : ℝ := 1/(2*(M:ℝ)*(N:ℝ))

lemma gap_pos (M N : ℕ) [NeZero M] [NeZero N] : 0<gap M N := by
  have hM : (0:ℝ)<M := by exact_mod_cast NeZero.pos M
  have hN : (0:ℝ)<N := by exact_mod_cast NeZero.pos N
  unfold gap
  positivity

lemma parameter_gap (M N : ℕ) [NeZero M] [NeZero N] (v : Fin 3→ℤ) (hv : v≠0) :
    gap M N≤‖realParameter M N v‖ := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  have hi' : v i≠0 := hi
  have hi1 : (1:ℝ)≤|(v i:ℝ)| := by exact_mod_cast Int.one_le_abs hi'
  have hM : (1:ℝ)≤M := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne M)
  have hN : (1:ℝ)≤N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hmp : (0:ℝ)<M := by positivity
  have hnp : (0:ℝ)<N := by positivity
  have hn := norm_nonneg (realParameter M N v)
  apply (div_le_iff₀ (show 0<2*(M:ℝ)*(N:ℝ) by positivity)).mpr
  have hh := norm_le_pi_norm (realParameter M N v) i
  rw [congrFun (realParameter_formula M N v) i] at hh
  fin_cases i
  · change (1:ℝ)≤|(v 0:ℝ)| at hi1
    change ‖(v 0:ℝ)/(2*(M:ℝ))‖≤_ at hh
    rw [norm_div,Real.norm_eq_abs,Real.norm_of_nonneg (by positivity : 0≤2*(M:ℝ))] at hh
    have h := (div_le_iff₀ (by positivity : 0<2*(M:ℝ))).mp hh
    have hm := mul_le_mul_of_nonneg_left hN (mul_nonneg (show 0≤2*(M:ℝ) by positivity) hn)
    nlinarith
  · change (1:ℝ)≤|(v 1:ℝ)| at hi1
    change ‖(v 1:ℝ)/(N:ℝ)‖≤_ at hh
    rw [norm_div,Real.norm_eq_abs,Real.norm_of_nonneg hnp.le] at hh
    have h := (div_le_iff₀ hnp).mp hh
    have hm := mul_le_mul_of_nonneg_left hM (mul_nonneg hnp.le hn)
    nlinarith
  · change (1:ℝ)≤|(v 2:ℝ)| at hi1
    change ‖(v 2:ℝ)‖≤_ at hh
    rw [Real.norm_eq_abs] at hh
    have hmn : 1≤2*(M:ℝ)*(N:ℝ) := by nlinarith
    have hm := mul_le_mul_of_nonneg_right hmn hn
    nlinarith

lemma point_gap (M N : ℕ) [NeZero M] [NeZero N] (r : Residues M N) (w : Fin 3→ℤ)
    (hw : point M N r w≠0) : gap M N≤‖point M N r w‖ := by
  apply parameter_gap
  intro h
  apply hw
  change realParameter M N (representative M N r+scale M N w)=0
  rw [h,realParameter_formula]
  simp

lemma compact_majorant_gap (M N : ℕ) [NeZero M] [NeZero N] {K : Set ℍ} (hK : IsCompact K) :
    ∃a : ℝ,0<a ∧ ∀z∈K,∀r : Residues M N,∀w : Fin 3→ℤ,
      point M N r w≠0 → a≤majorant z (point M N r w) := by
  obtain ⟨c,hc,h⟩ := TernaryThetaCoercivity.compact_lower hK
  refine ⟨c*(gap M N)^2,by positivity [gap_pos M N],?_⟩
  intro z hz r w hw
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (gap_pos M N).le (point_gap M N r w hw) 2) hc.le).trans (h z hz _)

end DirichletWeylBound.TernaryThetaRectangularVectorGap
