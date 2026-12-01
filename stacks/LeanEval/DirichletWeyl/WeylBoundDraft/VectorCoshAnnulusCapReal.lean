module

public import LeanEval.DirichletWeyl.WeylBoundDraft.VectorCoshAnnulusCap

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.VectorCoshAnnulusCapReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [CompleteSpace E] [IsScalarTower ℝ ℂ E]

theorem bound {a : ℝ → E} {c b y r R W M V : ℝ}
    (hc : 0<c) (hy : y≠0) (hr : 0<r) (hrR : r<R) (hRW : R≤W)
    (ha : ContDiff ℝ 1 a) (hac : HasCompactSupport a) (hi : Integrable (deriv a))
    (hclip : ∀v∈tsupport a,c≤CoshResidualPhase.shape v)
    (hs : Function.support a ⊆ Icc (-R) (-r) ∪ Icc r R)
    (hM : 0≤M) (hb : ∀v,‖a v‖≤M) (hV : 0≤V) (hv : (∫v : ℝ,‖deriv a v‖)≤V) :
    ‖∫v : ℝ,CoshMellinSmoothCutoff.phase c b y v • a v‖≤
      16*Real.cosh W*(M+V)*R/Real.sqrt |y| := by
  cases NormedSpace.restrictScalars_eq ℝ ℂ (E := E)
  exact VectorCoshAnnulusCap.bound hc hy hr hrR hRW ha hac hi hclip hs hM hb hV hv

/-- Cutoff-local form of the vector annulus estimate for arbitrary smooth amplitudes. -/
theorem cutoff_bound {f : ℝ → E} {κ : ℝ → ℂ} {c b y r R W M V : ℝ}
    (hc : 0<c) (hy : y≠0) (hr : 0<r) (hrR : r<R) (hRW : R≤W)
    (hf : ContDiff ℝ 1 f) (hκ : ContDiff ℝ 1 κ) (hκc : HasCompactSupport κ)
    (hi : Integrable (deriv (fun v => κ v • f v)))
    (hclip : ∀v∈tsupport κ,c≤CoshResidualPhase.shape v)
    (hs : Function.support κ ⊆ Icc (-R) (-r) ∪ Icc r R)
    (hM : 0≤M) (hb : ∀v,‖κ v • f v‖≤M) (hV : 0≤V)
    (hv : (∫v : ℝ,‖deriv (fun v => κ v • f v) v‖)≤V) :
    ‖∫v : ℝ,CoshMellinSmoothCutoff.phase c b y v • (κ v • f v)‖≤
      16*Real.cosh W*(M+V)*R/Real.sqrt |y| := by
  have hfs : tsupport (fun v => κ v • f v) ⊆ tsupport κ := tsupport_smul_subset_left κ f
  have hsupp : Function.support (fun v => κ v • f v) ⊆ Icc (-R) (-r) ∪ Icc r R := by
    intro v hv
    apply hs
    intro h
    exact hv (by change κ v • f v=0;rw [h,zero_smul])
  exact bound hc hy hr hrR hRW (hκ.smul hf) hκc.smul_right hi
    (fun v hv => hclip v (hfs hv)) hsupp hM hb hV hv

end DirichletWeylBound.VectorCoshAnnulusCapReal
