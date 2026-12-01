module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOddVectorBounds
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaCuspPairing

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaOddGaussianBound
open UpperHalfPlane TernaryThetaOddSchwartz TernaryThetaMajorant TernaryThetaOddVectorBounds
open TernaryThetaPartialDerivatives

lemma negative_le (z : ℍ) (w : Fin 3→ℝ) : |negative z w|≤2*(1+majorant z w) := by
  have h := negative_sq_le z w
  have hn := nonneg z w
  have ha := abs_nonneg (negative z w)
  have hs : |negative z w|^2=(negative z w)^2 := sq_abs _
  nlinarith [sq_nonneg (majorant z w),sq_nonneg (|negative z w|-2*(1+majorant z w))]

lemma negative_exp_bound {b : ℝ} (hb : 0<b) (z : ℍ) (w : Fin 3→ℝ) :
    |negative z w| *Real.exp (-b*majorant z w)≤2*(1+1/b) := by
  have h0 : Real.exp (-b*majorant z w)≤1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le) (nonneg z w))
  have h1 := TernaryThetaCuspPairing.polynomial_exp_bound hb 1 (nonneg z w)
  norm_num only [pow_one,Nat.factorial_one,Nat.cast_one] at h1
  have h2 := mul_le_mul_of_nonneg_right (negative_le z w) (Real.exp_pos (-b*majorant z w)).le
  nlinarith

/-- A source-uniform bound by the same positive Gaussian with half the height parameter. -/
lemma norm_test_le {δ : ℝ} (hδ : 0<δ) (z τ : ℍ) (hτ : δ≤τ.im) (w : Fin 3→ℝ) :
    ‖test z τ w‖≤(2*(1+1/(Real.pi*δ)))*Real.exp (-(Real.pi*τ.im)*majorant z w) := by
  have hb : 0<Real.pi*δ := mul_pos Real.pi_pos hδ
  have he : Real.exp (-(Real.pi*τ.im)*majorant z w)≤Real.exp (-(Real.pi*δ)*majorant z w) := by
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτ Real.pi_pos.le) (nonneg z w)
    linarith
  have hn := (mul_le_mul_of_nonneg_left he (abs_nonneg (negative z w))).trans
    (negative_exp_bound hb z w)
  have hnorm : ‖test z τ w‖=|negative z w| *Real.exp (-(2*Real.pi*τ.im)*majorant z w) := by
    rw [test_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    congr 1
    simp [scalarTerm,uFactor,vFactor,Complex.norm_exp]
    ring
  rw [hnorm]
  calc
    _=(|negative z w| *Real.exp (-(Real.pi*τ.im)*majorant z w))*
      Real.exp (-(Real.pi*τ.im)*majorant z w) := by
        simp only [mul_assoc]
        rw [←Real.exp_add]
        congr 2
        ring
    _≤_ := mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le

end DirichletWeylBound.TernaryThetaOddGaussianBound
