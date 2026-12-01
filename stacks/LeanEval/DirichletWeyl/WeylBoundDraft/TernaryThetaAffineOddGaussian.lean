module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AffineFiniteComparison
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRamifiedOddCoefficient

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaAffineOddGaussian
open UpperHalfPlane Complex
open AffineFiniteComparison
variable {q : ℕ}

/-- The literal fixed-height affine odd Gaussian on the original integer parameter. -/
def gaussian (χ : DirichletCharacter ℂ q) (v : ℝ) (w : Fin 3→ℤ) (z : ℍ) : ℂ :=
  AffineThetaFinite.indexed χ w*(TernaryThetaOddSchwartz.negative z (TernaryThetaCosetKernel.point (q*q) 0 w):ℂ)*
    (Real.exp (-(2*Real.pi*v)*TernaryThetaMajorant.majorant z (TernaryThetaCosetKernel.point (q*q) 0 w)):ℂ)

lemma gaussian_eq (χ : DirichletCharacter ℂ q) (v : ℝ) (w : Fin 3→ℤ) (z : ℍ) :
    gaussian χ v w z=if condition q w then TernaryThetaRamifiedOddCoefficient.gaussian χ v w z else 0 := by
  classical
  unfold gaussian AffineThetaFinite.indexed AffineThetaFinite.finite TernaryThetaRamifiedOddCoefficient.gaussian condition
  split_ifs <;> simp [TernaryThetaLattice.parameter]

lemma norm_gaussian_le (χ : DirichletCharacter ℂ q) (v : ℝ) (w : Fin 3→ℤ) (z : ℍ) :
    ‖gaussian χ v w z‖≤‖TernaryThetaRamifiedOddCoefficient.gaussian χ v w z‖ := by
  rw [gaussian_eq]
  split_ifs
  · exact le_rfl
  · simpa only [norm_zero] using norm_nonneg (TernaryThetaRamifiedOddCoefficient.gaussian χ v w z)

variable [NeZero q]

lemma continuous_gaussian (χ : DirichletCharacter ℂ q) (v : ℝ) (hv : 0<v) (w : Fin 3→ℤ) :
    Continuous (gaussian χ v w) := by
  by_cases hs : condition q w
  · simp_rw [show gaussian χ v w=(fun z=>TernaryThetaRamifiedOddCoefficient.gaussian χ v w z) by funext z; simp only [gaussian_eq,ite_eq_left hs]]
    exact TernaryThetaRamifiedOddCoefficient.continuous_gaussian χ v hv w
  · have he : gaussian χ v w=fun _=>0 := by funext z; simp only [gaussian_eq,ite_eq_right hs]
    rw [he]
    exact continuous_const

/-- The genuine norm-n quadratic fiber, including every zero and isotropic vector when n=0. -/
def fiberSum (χ : DirichletCharacter ℂ q) (n : ℤ) (z : ℍ) (v : ℝ) : ℂ :=
  ∑'w : Fin 3→ℤ,if TernaryThetaFrequency.index (q*q) 0 w=n then gaussian χ v w z else 0

end DirichletWeylBound.TernaryThetaAffineOddGaussian
