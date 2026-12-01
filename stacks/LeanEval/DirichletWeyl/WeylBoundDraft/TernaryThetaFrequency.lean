module
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaCosetTranslation
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.TernaryThetaFrequency
open UpperHalfPlane Complex MeasureTheory
open TernaryTraceZero TernaryThetaDiscriminant TernaryThetaCosetArithmetic
open TernaryThetaCosetKernel TernaryThetaCosetTranslation TernaryThetaPartialDerivatives

/-- The actual integer offset of a coset point's quadratic value. -/
def index (N : ℕ) (r : Residues N) (w : Fin 3 → ℤ) : ℤ :=
  representative N r 0*w 0+w 0^2+representative N r 1*w 2+
    representative N r 2*w 1+(N:ℤ)*w 1*w 2

def frequency (N : ℕ) (r : Residues N) (n : ℤ) : ℝ :=
  quadratic (realParameter N (representative N r)) + (n:ℝ)

lemma quadratic_point (N : ℕ) [NeZero N] (r : Residues N) (w : Fin 3 → ℤ) :
    quadratic (point N r w) = frequency N r (index N r w) := by
  have h : quadratic (point N r w) - quadratic (realParameter N (representative N r)) = (index N r w:ℝ) := by
    unfold point index
    rw [quadratic_realParameter,quadratic_realParameter]
    exact_mod_cast quadratic_shift N (representative N r) w
  unfold frequency
  linarith

lemma frequency_injective (N : ℕ) (r : Residues N) : Function.Injective (frequency N r) := by
  intro n m h
  exact_mod_cast add_left_cancel h

lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by simp [e,Complex.norm_exp]

lemma continuous_e : Continuous e := by
  unfold e
  fun_prop

lemma integral_e_int (n : ℤ) :
    (∫ x : ℝ in 0..1, e ((n:ℝ)*x)) = if n=0 then 1 else 0 := by
  by_cases hn : n = 0
  · simp [hn,e]
  simp only [hn,↓reduceIte]
  have hc : (n:ℂ)*(2*Real.pi*Complex.I) ≠ 0 := by
    exact mul_ne_zero (by exact_mod_cast hn) (by exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
  have h := integral_exp_mul_complex (a:=0) (b:=1) hc
  simp only [Complex.ofReal_zero,Complex.ofReal_one,mul_one,mul_zero,Complex.exp_zero,
    Complex.exp_int_mul_two_pi_mul_I,sub_self,zero_div] at h
  convert h using 1
  congr 1
  funext x
  unfold e
  congr 1
  push_cast
  ring

lemma scalar_factor (z : ℍ) (u v : ℝ) (w : Fin 3 → ℝ) :
    scalarTerm z u v w = e (quadratic w*u) *
      (Real.exp (-(2*Real.pi*v)*TernaryThetaMajorant.majorant z w):ℂ) := by
  unfold scalarTerm uFactor vFactor e
  rw [Complex.ofReal_exp,←Complex.exp_add]
  congr 1
  push_cast
  ring

lemma summand_phase (N : ℕ) [NeZero N] (r : Residues N) (n : ℤ) (z : ℍ)
    (v x : ℝ) (w : Fin 3 → ℤ) :
    e (-frequency N r n*x)*scalarTerm z x v (point N r w) =
      e (((index N r w-n:ℤ):ℝ)*x)*
        (Real.exp (-(2*Real.pi*v)*TernaryThetaMajorant.majorant z (point N r w)):ℂ) := by
  rw [scalar_factor,←mul_assoc,←e_add,quadratic_point]
  congr 2
  unfold frequency
  push_cast
  ring

/-- Exact frequency selection for each original coset summand. -/
lemma summand_coefficient (N : ℕ) [NeZero N] (r : Residues N) (n : ℤ) (z : ℍ)
    (v : ℝ) (w : Fin 3 → ℤ) :
    (∫ x : ℝ in 0..1, e (-frequency N r n*x)*scalarTerm z x v (point N r w)) =
      if index N r w=n then (Real.exp (-(2*Real.pi*v)*TernaryThetaMajorant.majorant z (point N r w)):ℂ) else 0 := by
  simp_rw [summand_phase]
  rw [intervalIntegral.integral_mul_const,integral_e_int]
  by_cases h : index N r w=n
  · simp [h]
  · simp [sub_ne_zero.mpr h,h]

end DirichletWeylBound.TernaryThetaFrequency
