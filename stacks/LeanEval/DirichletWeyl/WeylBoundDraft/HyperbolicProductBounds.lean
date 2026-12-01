module

public import LeanEval.DirichletWeyl.WeylBoundDraft.LaplacianProduct
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactQuotientGreen

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.HyperbolicProductBounds
open UpperHalfPlane Complex CompactEuclideanGreen CompactQuotientGreen
open scoped ContDiff

def scaledDerivative (F : ℍ → ℂ) (v : ℂ) (z : ℍ) : ℂ := (z.im : ℂ)*D (coord F) v z

lemma Delta_mul (F G : ℍ → ℂ) (z : ℍ)
    (hF : ContDiffAt ℝ 2 (coord F) z) (hG : ContDiffAt ℝ 2 (coord G) z) :
    Delta (fun w => F w*G w) z = Delta F z*G z+F z*Delta G z-
      2*(scaledDerivative F 1 z*scaledDerivative G 1 z+
        scaledDerivative F Complex.I z*scaledDerivative G Complex.I z) := by
  change hypLap (fun w => coord F w*coord G w) z = _
  rw [hypLap,LaplacianProduct.lap_mul hF hG]
  simp only [Delta,hypLap,scaledDerivative,coord_coe,show (z : ℂ).im = z.im from rfl]
  ring

lemma norm_Delta_mul_le (F G : ℍ → ℂ) (z : ℍ)
    (hF : ContDiffAt ℝ 2 (coord F) z) (hG : ContDiffAt ℝ 2 (coord G) z)
    {A B : ℝ} (_hA : 0 ≤ A) (_hB : 0 ≤ B)
    (hf : ‖F z‖ ≤ 1) (hd : ‖Delta F z‖ ≤ B)
    (h1 : ‖scaledDerivative F 1 z‖ ≤ A) (hi : ‖scaledDerivative F Complex.I z‖ ≤ A) :
    ‖Delta (fun w => F w*G w) z‖ ≤ B*‖G z‖+‖Delta G z‖+
      2*A*(‖scaledDerivative G 1 z‖+‖scaledDerivative G Complex.I z‖) := by
  rw [Delta_mul F G z hF hG]
  calc
    _ ≤ ‖Delta F z*G z‖+‖F z*Delta G z‖+
        ‖2*(scaledDerivative F 1 z*scaledDerivative G 1 z+
          scaledDerivative F Complex.I z*scaledDerivative G Complex.I z)‖ :=
      (norm_sub_le _ _).trans (by gcongr;exact norm_add_le _ _)
    _ ≤ B*‖G z‖+1*‖Delta G z‖+
        2*(A*‖scaledDerivative G 1 z‖+A*‖scaledDerivative G Complex.I z‖) := by
      simp only [norm_mul,norm_ofNat]
      gcongr
      exact (norm_add_le _ _).trans (by simp only [norm_mul];gcongr)
    _ = _ := by ring

end DirichletWeylBound.HyperbolicProductBounds
