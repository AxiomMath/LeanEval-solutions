module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRamifiedEvenFinite
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaCosetRegularity

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaRamifiedEvenMajorant
open UpperHalfPlane Complex TernaryThetaLattice
open TernaryThetaRamifiedEvenFinite

/-- Same positive target height, with zero real part; no conductor or lattice change. -/
def height (τ : ℍ) : ℍ := ⟨(τ.im:ℂ)*Complex.I,by simpa using τ.im_pos⟩

lemma height_re (τ : ℍ) : (height τ).re=0 := by simp [height]
lemma height_im (τ : ℍ) : (height τ).im=τ.im := by simp [height]
lemma continuous_height : Continuous height :=
  ((Complex.continuous_ofReal.comp UpperHalfPlane.continuous_im).mul continuous_const).upperHalfPlaneMk _

/-- At purely imaginary target height the old unweighted kernel is literally its positive norm. -/
lemma positive_term {N : ℕ} (z τ : ℍ) (v : Lattice N) :
    TernaryThetaKernel.term z (height τ) v=(‖TernaryThetaKernel.term z τ v‖:ℂ) := by
  rw [TernaryThetaKernel.term,height_re,height_im,TernaryThetaKernel.norm_term]
  simp only [mul_zero,zero_mul,ofReal_zero,add_zero,ofReal_exp]

lemma positive_raw (N : ℕ) (z τ : ℍ) :
    ‖TernaryThetaKernel.raw N z (height τ)‖=∑'v : Lattice N,‖TernaryThetaKernel.term z τ v‖ := by
  simp_rw [TernaryThetaKernel.raw,positive_term]
  rw [←Complex.ofReal_tsum,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (tsum_nonneg (fun _=>norm_nonneg _))]

variable {q : ℕ} [NeZero q]

/-- Original ramified sum is dominated by the unweighted positive kernel on the same lattice. -/
lemma raw_le (χ : DirichletCharacter ℂ q) (z τ : ℍ) :
    ‖raw χ z τ‖≤‖TernaryThetaKernel.raw (q*q) z (height τ)‖ := by
  rw [positive_raw]
  exact (norm_tsum_le_tsum_norm (summable_term χ z τ).norm).trans
    ((summable_term χ z τ).norm.tsum_le_tsum (norm_term_le χ z τ)
      (TernaryThetaKernel.summable_norm z τ))

/-- Exact sqrt(v) allows reuse of the genuine zero-coset pairing bounds. -/
lemma normalized_le (χ : DirichletCharacter ℂ q) (z τ : ℍ) :
    ‖normalized χ z τ‖≤‖TernaryThetaCosetKernel.normalized (q*q) 0 z (height τ)‖ := by
  rw [normalized,TernaryThetaCosetKernel.normalized,TernaryThetaCosetRegularity.raw_zero,
    height_im,norm_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left (raw_le χ z τ) (norm_nonneg _)

end DirichletWeylBound.TernaryThetaRamifiedEvenMajorant
