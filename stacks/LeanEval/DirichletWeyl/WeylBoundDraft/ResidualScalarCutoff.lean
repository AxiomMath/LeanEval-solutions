module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CoshResidualShapeBounds
public import LeanEval.DirichletWeyl.WeylBoundDraft.PositiveIntervalCutoff

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set
open scoped ContDiff
namespace DirichletWeylBound.ResidualScalarCutoff

def lower (d lo : ℝ) : ℝ := lo*d^2/Real.cosh 1^2
def upper (D hi : ℝ) : ℝ := hi*Real.cosh 1^2*D^2
def cutoff (d D lo hi : ℝ) : ℝ → ℂ := PositiveIntervalCutoff.cutoff (lower d lo) (upper D hi)

lemma lower_pos {d lo : ℝ} (hd : 0<d) (hlo : 0<lo) : 0<lower d lo := by unfold lower;positivity
lemma upper_pos {D hi : ℝ} (hD : 0<D) (hhi : 0<hi) : 0<upper D hi := by unfold upper;positivity
lemma contDiff (d D lo hi : ℝ) : ContDiff ℝ ∞ (cutoff d D lo hi) := PositiveIntervalCutoff.contDiff _ _

lemma normalized_mem {x U R d D lo hi ξ v : ℝ} (hx : 0<x) (hU : 0<U)
    (hd : 0<d) (hD : 0<D) (hlo : 0<lo) (hξ : ξ∈Icc lo hi) (hv : |v|≤1)
    (hl : d*R≤|v|) (hu : |v|≤D*R) (hR : 0≤R) (hscale : x*R^2=U) :
    (x/U)*ξ*CoshResidualPhase.shape v∈Icc (lower d lo) (upper D hi) := by
  obtain ⟨h₁,h₂⟩ := CoshResidualShapeBounds.normalized_annulus hx hU hd hD.le hv hl hu hR hscale
  have hξ0 : 0≤ξ := (hlo.trans_le hξ.1).le
  have harg : 0≤(x/U)*CoshResidualPhase.shape v := mul_nonneg (by positivity) (CoshResidualPhase.shape_nonneg v)
  constructor
  · have h := mul_le_mul hξ.1 h₁ (by positivity) hξ0
    dsimp [lower]
    convert h using 1 <;> ring
  · have h := mul_le_mul hξ.2 h₂ harg (hlo.trans_le (hξ.1.trans hξ.2)).le
    dsimp [upper]
    convert h using 1 <;> ring

/-- A single fixed smooth positive cutoff is exactly inactive on every normalized
retained physical annulus. The true residual phase, including its U factor, is preserved. -/
theorem exact_phase {x U R d D lo hi ξ v : ℝ} (hx : 0<x) (hU : 0<U)
    (hd : 0<d) (hD : 0<D) (hlo : 0<lo) (hξ : ξ∈Icc lo hi) (hv : |v|≤1)
    (hl : d*R≤|v|) (hu : |v|≤D*R) (hR : 0≤R) (hscale : x*R^2=U) (σ : ℝ) :
    CubicPhaseMellin.phaseProfile (cutoff d D lo hi) (2*Real.pi*σ*U)
      ((x/U)*ξ*CoshResidualPhase.shape v)=CoshResidualPhase.factor (σ*x*ξ) v := by
  have hhi : 0<hi := hlo.trans_le (hξ.1.trans hξ.2)
  rw [cutoff,PositiveIntervalCutoff.phase_eq (lower_pos hd hlo) (upper_pos hD hhi)
    (normalized_mem hx hU hd hD hlo hξ hv hl hu hR hscale)]
  unfold CoshResidualPhase.factor
  congr 1
  push_cast
  have hUc : (U:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hU.ne'
  field_simp

end DirichletWeylBound.ResidualScalarCutoff
