module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CoshResidualPhase
public import LeanEval.DirichletWeyl.WeylBoundDraft.CoupledPoissonDomination
public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortMellinSeparation
public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortPacketIdentity

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set
open scoped ContDiff
namespace DirichletWeylBound.CoshMellinSmoothCutoff
open CoupledPoissonDomination ShortMellinSeparation

/-- A globally smooth logarithmic phase used only where its clip is proved inactive. -/
def phase (c b y v : ℝ) : ℂ :=
  Complex.exp (((y*Real.log (positiveClip c (CoshResidualPhase.shape v))-2*b*v:ℝ):ℂ)*I)

lemma contDiff_phase {c : ℝ} (hc : 0<c) (b y : ℝ) : ContDiff ℝ ∞ (phase c b y) := by
  have hp : ∀v, 0<positiveClip c (CoshResidualPhase.shape v) := fun v =>
    (half_pos hc).trans_le (positiveClip_lower hc _)
  have hl := ((contDiff_positiveClip c).comp CoshResidualPhase.contDiff_shape).log (fun v => (hp v).ne')
  exact ((Complex.ofRealCLM.contDiff.comp
    ((contDiff_const.mul hl).sub (contDiff_const.mul contDiff_id))).mul contDiff_const).cexp

lemma contDiff_joint_phase {c : ℝ} (hc : 0<c) (b : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ×ℝ => phase c b p.1 p.2) := by
  have hp : ∀v, 0<positiveClip c (CoshResidualPhase.shape v) := fun v =>
    (half_pos hc).trans_le (positiveClip_lower hc _)
  have hl : ContDiff ℝ ∞ (fun p : ℝ×ℝ => Real.log (positiveClip c (CoshResidualPhase.shape p.2))) :=
    (((contDiff_positiveClip c).comp CoshResidualPhase.contDiff_shape).comp contDiff_snd).log
    (fun p => (hp p.2).ne')
  exact ((Complex.ofRealCLM.contDiff.comp
    ((contDiff_fst.mul hl).sub (contDiff_const.mul contDiff_snd))).mul contDiff_const).cexp

lemma norm_phase (c b y v : ℝ) : ‖phase c b y v‖=1 := by
  simp [phase,Complex.norm_exp]

lemma phase_eq {c v : ℝ} (hc : 0<c) (hv : c ≤ CoshResidualPhase.shape v) (b y : ℝ) :
    phase c b y v=character (CoshResidualPhase.shape v) y*ShortPacketIdentity.centerPhase (-1) b v := by
  rw [phase,positiveClip_eq hc hv,character,ShortPacketIdentity.centerPhase,← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Any genuine compact cutoff avoiding zero admits an inactive logarithmic clip on its support. -/
theorem exists_clip {κ : ℝ → ℂ} (hκ : HasCompactSupport κ) (hz : 0∉tsupport κ) :
    ∃c : ℝ, 0<c ∧ ∀v∈tsupport κ, c ≤ CoshResidualPhase.shape v := by
  by_cases he : (tsupport κ).Nonempty
  · obtain ⟨v,hv,hm⟩ := hκ.exists_isMinOn he CoshResidualPhase.contDiff_shape.continuous.continuousOn
    have hv0 : v≠0 := fun h => hz (h ▸ hv)
    exact ⟨CoshResidualPhase.shape v,CoshResidualPhase.shape_pos hv0,hm⟩
  · exact ⟨1,by norm_num,fun v hv => False.elim (he ⟨v,hv⟩)⟩

/-- The smooth clipped oscillation times the actual cutoff is exactly the original oscillation. -/
lemma cutoff_phase_eq {κ : ℝ → ℂ} {c : ℝ} (hc : 0<c)
    (hκ : ∀v∈tsupport κ, c ≤ CoshResidualPhase.shape v) (b y v : ℝ) :
    κ v*phase c b y v=
      κ v*(character (CoshResidualPhase.shape v) y*ShortPacketIdentity.centerPhase (-1) b v) := by
  by_cases hv : v∈tsupport κ
  · rw [phase_eq hc (hκ v hv)]
  · simp [image_eq_zero_of_notMem_tsupport hv]

end DirichletWeylBound.CoshMellinSmoothCutoff
