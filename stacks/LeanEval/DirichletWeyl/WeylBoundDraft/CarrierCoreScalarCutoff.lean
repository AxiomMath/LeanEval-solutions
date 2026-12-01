module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierCorePartition
public import LeanEval.DirichletWeyl.WeylBoundDraft.ResidualScalarCutoff

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set
open scoped ContDiff
namespace DirichletWeylBound.CarrierCoreScalarCutoff

/-- The genuine physical core retains the fixed outer cutoff. -/
def physical (ψ : ℝ → ℂ) (d D R v : ℝ) : ℂ :=
  ψ v*CarrierCorePartition.core d D (v/R)

lemma smooth {ψ : ℝ → ℂ} (hψ : ContDiff ℝ ∞ ψ) (d D R : ℝ) :
    ContDiff ℝ ∞ (physical ψ d D R) :=
  hψ.mul ((CarrierCorePartition.smooth_core d D).comp (by fun_prop))

lemma support_bounds {ψ : ℝ → ℂ} {d D R δ v : ℝ}
    (hd : 0<d) (hdD : d≤D) (hR : 0<R) (hs : Function.support ψ⊆Icc (-δ) δ)
    (hv : physical ψ d D R v≠0) : d*R≤|v| ∧ |v|≤2*D*R ∧ |v|≤δ := by
  have hp : ψ v≠0 := fun h => hv (by simp [physical,h])
  have hc : CarrierCorePartition.core d D (v/R)≠0 := fun h => hv (by simp [physical,h])
  have hl : d < |v/R| := lt_of_not_ge (fun h => hc (CarrierCorePartition.core_zero_low hd hdD h))
  have hu : |v/R| < 2*D := lt_of_not_ge (fun h => hc (CarrierCorePartition.core_zero_high hd hdD h))
  rw [abs_div,abs_of_pos hR] at hl hu
  exact ⟨((lt_div_iff₀ hR).mp hl).le,((div_lt_iff₀ hR).mp hu).le,abs_le.mpr (hs hp)⟩

lemma tsupport_bounds {ψ : ℝ → ℂ} {d D R δ : ℝ}
    (hd : 0<d) (hdD : d≤D) (hR : 0<R) (hs : Function.support ψ⊆Icc (-δ) δ) :
    tsupport (physical ψ d D R)⊆{v | d*R≤|v| ∧ |v|≤2*D*R ∧ |v|≤δ} := by
  apply closure_minimal (fun v hv => support_bounds hd hdD hR hs hv)
  exact (isClosed_le continuous_const continuous_abs).inter
    ((isClosed_le continuous_abs continuous_const).inter (isClosed_le continuous_abs continuous_const))

lemma clip {ψ : ℝ → ℂ} {d D R δ : ℝ}
    (hd : 0<d) (hdD : d≤D) (hR : 0<R) (hδ : δ≤1)
    (hs : Function.support ψ⊆Icc (-δ) δ) {v : ℝ}
    (hv : v∈tsupport (physical ψ d D R)) :
    (d*R)^2/Real.cosh 1^2≤CoshResidualPhase.shape v := by
  obtain ⟨hl,hu,hvδ⟩ := tsupport_bounds hd hdD hR hs hv
  have hsq : (d*R)^2≤v^2 := by
    have h := mul_self_le_mul_self (by positivity : 0≤d*R) hl
    nlinarith [sq_abs v]
  exact (div_le_div_of_nonneg_right hsq (by positivity)).trans
    (CoshResidualShapeBounds.quadratic (hvδ.trans hδ)).1

/-- The actual core lies in a single fixed positive scalar cutoff after normalizing by U. -/
lemma exact_phase {ψ : ℝ → ℂ} {d D R δ X U ξ lo hi v : ℝ}
    (hd : 0<d) (hdD : d≤D) (hR : 0<R) (hδ : δ≤1)
    (hs : Function.support ψ⊆Icc (-δ) δ) (hX : 0<X) (hU : 0<U)
    (hscale : X*R^2=U) (hlo : 0<lo) (hξ : ξ∈Icc lo hi)
    (hv : physical ψ d D R v≠0) (σ : ℝ) :
    CubicPhaseMellin.phaseProfile (ResidualScalarCutoff.cutoff d (2*D) lo hi)
      (2*Real.pi*σ*U) ((X/U)*ξ*CoshResidualPhase.shape v)=
        CoshResidualPhase.factor (σ*X*ξ) v := by
  obtain ⟨hl,hu,hvδ⟩ := support_bounds hd hdD hR hs hv
  have hD : 0<D := hd.trans_le hdD
  exact ResidualScalarCutoff.exact_phase hX hU hd (by positivity) hlo hξ
    (hvδ.trans hδ) hl hu hR.le hscale σ

end DirichletWeylBound.CarrierCoreScalarCutoff
