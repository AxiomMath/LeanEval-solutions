module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRationalSplitConjugacy

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaRationalSplitGaussian
open UpperHalfPlane MeasureTheory TernaryTraceZero TernaryThetaEffectiveOrbits
open TernaryThetaRationalSplitConjugacy
variable {q : ℕ} [NeZero q]

/-- The parity-free original majorant identity for every chosen rational translate. -/
lemma majorant (w : Fiber (q*q) 0 1) (z : ℍ) :
    TernaryThetaMajorant.majorant (real w • z) (TernaryThetaCosetKernel.point (q*q) 0 w)=
      1+2*(z.re/z.im)^2 := by
  rw [point_eq_conjugate,TernaryThetaMajorant.invariant,
    TernaryThetaCoordinates.majorant_coordinates]
  simp
  ring

lemma negative (w : Fiber (q*q) 0 1) (z : ℍ) :
    TernaryThetaOddSchwartz.negative (real w • z) (TernaryThetaCosetKernel.point (q*q) 0 w)=
      2*z.re/z.im := by
  rw [point_eq_conjugate,TernaryThetaOddSchwartz.negative_invariant,
    TernaryThetaOddSchwartz.negative_formula]
  simp

/-- The true diagonal odd Gaussian without any arithmetic coefficient. -/
def baseOdd (v : ℝ) (z : ℍ) : ℂ :=
  ((2*z.re/z.im)*Real.exp (-(2*Real.pi*v)*(1+2*(z.re/z.im)^2)):ℝ)

lemma gaussian (χ : DirichletCharacter ℂ q) (v : ℝ) (w : Fiber (q*q) 0 1) (z : ℍ) :
    TernaryThetaRamifiedOddCoefficient.gaussian χ v w (real w • z)=
      χ (w.val 0:ZMod q)*baseOdd v z := by
  rw [TernaryThetaRamifiedOddCoefficient.gaussian,negative,majorant,baseOdd,Complex.ofReal_mul]
  ring

omit [NeZero q] in
lemma measure_preserving (w : Fiber (q*q) 0 1) :
    MeasurePreserving (fun z : ℍ=>real w • z) volume volume :=
  measurePreserving_smul ((real w) : Matrix.GeneralLinearGroup (Fin 2) ℝ) volume

omit [NeZero q] in
lemma continuous_action (w : Fiber (q*q) 0 1) : Continuous (fun z : ℍ=>real w • z) :=
  continuous_const_smul _

end DirichletWeylBound.TernaryThetaRationalSplitGaussian
