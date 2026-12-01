module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhNearScale
public import LeanEval.DirichletWeyl.WeylBoundDraft.SmallXPowerAbsorption

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.SinhNearOriginalRadius
open Real Set

/-- The exact nonlinear sinh slope on any fixed compact physical v interval. -/
lemma abs_sinh_le {B v : ℝ} (hB : 0≤B) (hv : |v|≤B) : |Real.sinh v|≤Real.cosh B*|v| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x (_ : x∈Icc (-B) B)=>Real.differentiable_sinh x)
    (fun x (hx : x∈Icc (-B) B)=>show ‖deriv Real.sinh x‖≤Real.cosh B from by
      rw [Real.deriv_sinh,Real.norm_eq_abs,abs_of_pos (Real.cosh_pos _)]
      exact Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg hB];exact abs_le.mpr hx))
    (convex_Icc (-B) B) (x:=0) (y:=v) (by constructor <;> linarith) (abs_le.mp hv)
  simpa only [Real.sinh_zero,sub_zero,Real.norm_eq_abs] using h

/-- The original middle band permits R up to T, retaining a fixed nonlinear threshold. -/
lemma threshold_bound {T X R : ℝ} (hX : 0<X) (hR : 0<R)
    (hTX : T/(64*Real.pi)≤X) (hRT : R≤T) :
    4*(X*Real.sinh (2*R/X))≤(8*Real.cosh (128*Real.pi))*R := by
  have hT : T≤X*(64*Real.pi) := (div_le_iff₀ (by positivity : 0<64*Real.pi)).mp hTX
  have hv : 0≤2*R/X := by positivity
  have hvB : |2*R/X|≤128*Real.pi := by
    rw [abs_of_nonneg hv]
    apply (div_le_iff₀ hX).mpr
    nlinarith
  have h := abs_sinh_le (by positivity : 0≤128*Real.pi) hvB
  rw [abs_of_nonneg hv,abs_of_nonneg (Real.sinh_nonneg_iff.mpr hv)] at h
  have hh := mul_le_mul_of_nonneg_left h (show 0≤4*X by positivity)
  have he : 4*X*(Real.cosh (128*Real.pi)*(2*R/X))=(8*Real.cosh (128*Real.pi))*R := by field_simp;ring
  nlinarith

lemma threshold_one_le : 1≤8*Real.cosh (128*Real.pi) := by nlinarith [Real.one_le_cosh (128*Real.pi)]

/-- Genuine original radius Q^eta is at most T in the admissible conductor range. -/
lemma radius_le_height {q T γ η : ℝ} (hq : 0<q) (hT : 1≤T) (hγ : 0<γ)
    (hη : 0≤η) (hwidth : (1+γ⁻¹)*η≤1) (hhigh : q^γ≤T) : (q*T)^η≤T := by
  have hT0 : 0<T := by linarith
  have h := Real.rpow_le_rpow (mul_pos hq hT0).le (SmallXPowerAbsorption.conductor_le hq hT hγ hhigh) hη
  rw [←Real.rpow_mul hT0.le] at h
  exact h.trans ((Real.rpow_le_rpow_of_exponent_le hT hwidth).trans_eq (Real.rpow_one T))
end DirichletWeylBound.SinhNearOriginalRadius
