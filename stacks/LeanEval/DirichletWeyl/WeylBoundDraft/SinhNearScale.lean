module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortSmallCoshPhase
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Real.Pi.Bounds

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.SinhNearScale
open Real

/-- On the true nearzero region, the nonlinear sinh frequency threshold is O(R). -/
lemma threshold_bound {X R : ℝ} (hX : 0<X) (hR : 0<R) (hRX : R≤X) :
    4*(X*Real.sinh (2*R/X))≤8*Real.cosh 3*R := by
  have hv : 0≤2*R/X := by positivity
  have hv3 : |2*R/X|≤3 := by
    rw [abs_of_nonneg hv]
    apply (div_le_iff₀ hX).mpr
    linarith
  have h := ShortSmallCoshPhase.abs_sinh_le hv3
  rw [abs_of_nonneg hv,abs_of_nonneg (Real.sinh_nonneg_iff.mpr hv)] at h
  have hh := mul_le_mul_of_nonneg_left h (show 0≤4*X by positivity)
  have he : 4*X*(Real.cosh 3*(2*R/X))=8*Real.cosh 3*R := by field_simp;ring
  nlinarith

/-- Exact cancellation of the large Gaussian-center scale on the genuine middle band. -/
lemma jet_scale_bound {T X R : ℝ} (hT : 0≤T) (hX : 0<X) (hR : 0≤R)
    (hTX : T/(64*Real.pi)≤X) {j N : ℕ} (hj : j≤N) :
    (1+T*R/X)^j≤(64*Real.pi)^N*(1+R)^j := by
  have hT' : T≤X*(64*Real.pi) := (div_le_iff₀ (by positivity : 0<64*Real.pi)).mp hTX
  have hratio : T*R/X≤64*Real.pi*R := (div_le_iff₀ hX).mpr (by nlinarith)
  have hc : 1≤64*Real.pi := by nlinarith [Real.pi_gt_three]
  calc
    _ ≤ ((64*Real.pi)*(1+R))^j := by gcongr;linarith
    _ = (64*Real.pi)^j*(1+R)^j := mul_pow _ _ _
    _ ≤ _ := by gcongr
end DirichletWeylBound.SinhNearScale
