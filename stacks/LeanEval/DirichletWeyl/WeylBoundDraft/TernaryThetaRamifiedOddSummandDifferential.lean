module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOddZRegularity
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOddSummandDifferential

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaRamifiedOddSummandDifferential
open Complex UpperHalfPlane TernaryThetaCosetKernel TernaryThetaCoordinates
open TernaryThetaSummandDifferential (weightLap)
open TernaryThetaOddSummandDifferential (kernel)

lemma weightLap_const_mul (k : ℝ) (c : ℂ) (F : ℝ→ℝ→ℂ) (u v : ℝ) :
    weightLap k (fun x y => c*F x y) u v=c*weightLap k F u v := by
  simp only [weightLap,TernaryThetaOddSummandDifferential.second_const_mul,deriv_const_mul_field]
  ring

variable {q : ℕ}

/-- Original fixed-character summand on the same q² zero-coset parameter lattice. -/
def summand (χ : DirichletCharacter ℂ q) (w : Fin 3→ℤ) (x y u v : ℝ) : ℂ :=
  χ (w 0:ZMod q)*kernel (2*Real.pi) x y u v (point (q*q) 0 w)

lemma intertwining (χ : DirichletCharacter ℂ q) (w : Fin 3→ℤ) (x y u v : ℝ)
    (hy : 0<y) (hv : 0<v) :
    weightLap 0 (fun x y => summand χ w x y u v) x y=
      4*weightLap (-1/2) (fun u v => summand χ w x y u v) u v-2*summand χ w x y u v := by
  simp only [summand,weightLap_const_mul]
  rw [TernaryThetaOddSummandDifferential.intertwining _ _ _ _ _ _ hy hv]
  ring

variable [NeZero q]

omit [NeZero q] in
lemma logTerm_eq_summand (χ : DirichletCharacter ℂ q) (τ : ℍ) (w : Fin 3→ℤ)
    (x y : ℝ) (hy : 0<y) :
    TernaryThetaOddZRegularity.logTerm χ τ w (x,Real.log y)=summand χ w x y τ.re τ.im := by
  have h := TernaryThetaOddSummandDifferential.kernel_eq_test (logPoint (x,Real.log y)) τ (point (q*q) 0 w)
  rw [TernaryThetaOddSchwartz.test_apply] at h
  simp only [logPoint_re,logPoint_im,Real.exp_log hy] at h
  rw [summand,h]
  unfold TernaryThetaOddZRegularity.logTerm TernaryThetaNegativeJets.logNegative
  ring

lemma summand_eq_indexed (χ : DirichletCharacter ℂ q) (z τ : ℍ) (w : Fin 3→ℤ) :
    summand χ w z.re z.im τ.re τ.im=
      ((τ.im^(3/2:ℝ):ℝ):ℂ)*TernaryThetaRamifiedOddBounds.indexedTerm χ z τ w := by
  rw [summand,TernaryThetaOddSummandDifferential.kernel_eq_test,
    TernaryThetaOddSchwartz.test_apply,TernaryThetaRamifiedOddRegularity.indexed_formula]
  unfold TernaryThetaCosetKernel.term
  ring

lemma normalized_eq_tsum (χ : DirichletCharacter ℂ q) (z τ : ℍ) :
    TernaryThetaRamifiedOddFinite.normalized χ z τ=∑'w,summand χ w z.re z.im τ.re τ.im := by
  simp_rw [summand_eq_indexed]
  rw [tsum_mul_left,TernaryThetaRamifiedOddFinite.normalized,TernaryThetaRamifiedOddBounds.raw_eq]

lemma summable_summand (χ : DirichletCharacter ℂ q) (z τ : ℍ) :
    Summable (fun w => summand χ w z.re z.im τ.re τ.im) := by
  simp_rw [summand_eq_indexed]
  exact (TernaryThetaRamifiedOddBounds.summable_indexed χ z τ).mul_left _

end DirichletWeylBound.TernaryThetaRamifiedOddSummandDifferential
