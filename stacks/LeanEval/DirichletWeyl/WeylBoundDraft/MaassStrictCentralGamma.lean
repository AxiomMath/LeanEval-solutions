module
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import LeanEval.DirichletWeyl.WeylBoundDraft.MaassStrictSpectralOrder
public import Mathlib.Analysis.RCLike.Sqrt

set_option maxSynthPendingDepth 3

@[expose] public section
namespace DirichletWeylBound.MaassStrictCentralGamma

/-- The two even central Gamma arguments lie in the positive real half-plane for strict order. -/
theorem real_parts {ν : ℂ} (hν : |ν.re|<1/2) (t : ℝ) :
    0<((1/2+Complex.I*t+ν)/2).re ∧ 0<((1/2+Complex.I*t-ν)/2).re := by
  have h := abs_lt.mp hν
  simp only [Complex.div_ofNat_re,Complex.add_re,Complex.sub_re,Complex.mul_re,
    Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,
    mul_zero,zero_mul,sub_zero]
  constructor <;> linarith

/-- Both central even Gamma factors are nonzero, uniformly over ordinary and exceptional orders. -/
theorem nonzero {ν : ℂ} (hν : |ν.re|<1/2) (t : ℝ) :
    Complex.Gamma ((1/2+Complex.I*t+ν)/2)≠0 ∧
      Complex.Gamma ((1/2+Complex.I*t-ν)/2)≠0 :=
  ⟨Complex.Gamma_ne_zero_of_re_pos (real_parts hν t).1,
    Complex.Gamma_ne_zero_of_re_pos (real_parts hν t).2⟩

/-- Positive actual spectral value supplies nonzero central Gamma factors at canonical order. -/
theorem canonical {lam : ℝ} (hL : 0<lam) (t : ℝ) :
    Complex.Gamma ((1/2+Complex.I*t+Complex.sqrt (1/4-(lam:ℂ)))/2)≠0 ∧
      Complex.Gamma ((1/2+Complex.I*t-Complex.sqrt (1/4-(lam:ℂ)))/2)≠0 :=
  nonzero (MaassStrictSpectralOrder.sqrt_bound hL) t

end DirichletWeylBound.MaassStrictCentralGamma
