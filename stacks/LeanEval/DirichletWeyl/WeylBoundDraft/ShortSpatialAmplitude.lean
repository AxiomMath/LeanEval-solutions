module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortPacketComplete
public import LeanEval.DirichletWeyl.WeylBoundDraft.TriplePhaseIntegral
public import LeanEval.DirichletWeyl.WeylBoundDraft.RescaledMinusJets

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ShortSpatialAmplitude
open Complex MeasureTheory Set Filter CoupledPoissonWeight
open scoped ContDiff Topology

/-- The original cosh amplitude is jointly smooth in its two positive GL₂ variables and v. -/
lemma contDiffOn_amplitude {q : ℕ} (χ : DirichletCharacter ℂ q) {T Δ : ℝ}
    (hΔ : 1 ≤ Δ) (hDT : Δ ≤ T) :
    ContDiffOn ℝ ∞ (fun p : ShortPacketJoint.Domain =>
      ShortCoshAmplitude.amplitude χ T Δ p.1 p.2.1 p.2.2) ShortPacketJoint.region := by
  have hT : 0 ≤ T := by linarith
  have hp (s b : ℝ) (hs : s^2=1) (hb : |b|≤T) :
      ContDiffOn ℝ ∞ (fun p : ShortPacketJoint.Domain =>
        ShortPacketIdentity.centerPhase s b p.2.2 *
        ShortPacketEnvelope.normalizedJet χ 0 0 0 s T Δ b p.1 p.2.1 p.2.2)
        ShortPacketJoint.region := by
    apply ContDiffOn.mul
    · apply ContDiff.contDiffOn
      unfold ShortPacketIdentity.centerPhase
      exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
        (contDiff_snd.comp contDiff_snd))).cexp
    · exact ShortPacketComplete.contDiffOn_normalizedJet χ 0 0 0 hs hΔ hDT hb
  have h : ContDiffOn ℝ ∞ (fun p : ShortPacketJoint.Domain =>
      ShortPacketComplete.packetSum χ 0 0 T Δ p.1 p.2.1 p.2.2) ShortPacketJoint.region :=
    contDiffOn_const.mul ((((hp 1 T (by norm_num) (by rw [abs_of_nonneg hT])).add
      (hp (-1) T (by norm_num) (by rw [abs_of_nonneg hT]))).add
      (hp 1 (-T) (by norm_num) (by rw [abs_neg,abs_of_nonneg hT]))).add
      (hp (-1) (-T) (by norm_num) (by rw [abs_neg,abs_of_nonneg hT])))
  exact h.congr (fun p hp => ShortPacketComplete.amplitude_eq χ hΔ hDT hp.1 hp.2 p.2.2)

/-- Clipping strictly below the actual support leaves a neighborhood of its boundary unchanged. -/
def coordinate (i : Fin 3) (u : Space) : ℝ := CoupledPoissonDomination.positiveClip (1/4) (u i)

lemma coordinate_pos (i : Fin 3) (u : Space) : 0 < coordinate i u :=
  (by norm_num : (0:ℝ)<(1/4)/2).trans_le
    (CoupledPoissonDomination.positiveClip_lower (by norm_num) (u i))

lemma smooth_coordinate (i : Fin 3) : ContDiff ℝ ∞ (coordinate i) :=
  (CoupledPoissonDomination.contDiff_positiveClip (1/4)).comp (contDiff_coordinate i)

lemma coordinate_eq {u : Space} (hu : DyadicRescale.profile u ≠ 0) (i : Fin 3) :
    coordinate i u = u i :=
  CoupledPoissonDomination.positiveClip_eq (by norm_num)
    (by have := (RescaledMinusJets.profile_support hu i).1; linarith)

def amplitude {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ Y₁ Y₂ v : ℝ) (u : Space) : ℂ :=
  (DyadicRescale.profile u : ℂ) * ShortCoshAmplitude.amplitude χ T Δ
    (Y₁*coordinate 0 u) (Y₂*(coordinate 1 u*coordinate 2 u)) v

lemma smooth {q : ℕ} (χ : DirichletCharacter ℂ q) {T Δ Y₁ Y₂ : ℝ}
    (hΔ : 1 ≤ Δ) (hDT : Δ ≤ T) (hY₁ : 0 < Y₁) (hY₂ : 0 < Y₂) (v : ℝ) :
    ContDiff ℝ ∞ (amplitude χ T Δ Y₁ Y₂ v) := by
  apply (Complex.ofRealCLM.contDiff.comp DyadicRescale.contDiff_profile).mul
  apply (contDiffOn_amplitude χ hΔ hDT).comp_contDiff
    ((contDiff_const.mul (smooth_coordinate 0)).prodMk
      ((contDiff_const.mul ((smooth_coordinate 1).mul (smooth_coordinate 2))).prodMk contDiff_const))
  exact fun u => ⟨mul_pos hY₁ (coordinate_pos 0 u),
    mul_pos hY₂ (mul_pos (coordinate_pos 1 u) (coordinate_pos 2 u))⟩

lemma support_subset {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ Y₁ Y₂ v : ℝ) :
    Function.support (amplitude χ T Δ Y₁ Y₂ v) ⊆ TriplePhaseIntegral.unitBox := by
  intro u hu
  have hp : DyadicRescale.profile u ≠ 0 := by
    intro he
    exact hu (by simp [amplitude,he])
  exact RescaledMinusJets.profile_support hp

lemma continuous_joint {q : ℕ} (χ : DirichletCharacter ℂ q) {T Δ Y₁ Y₂ : ℝ}
    (hΔ : 1 ≤ Δ) (hDT : Δ ≤ T) (hY₁ : 0 < Y₁) (hY₂ : 0 < Y₂) :
    Continuous (fun p : Space × ℝ => amplitude χ T Δ Y₁ Y₂ p.2 p.1) := by
  apply Continuous.mul
  · exact Complex.continuous_ofReal.comp (DyadicRescale.contDiff_profile.continuous.comp continuous_fst)
  · apply (contDiffOn_amplitude χ hΔ hDT).continuousOn.comp_continuous
      (((continuous_const.mul ((smooth_coordinate 0).continuous.comp continuous_fst))).prodMk
        ((continuous_const.mul (((smooth_coordinate 1).continuous.comp continuous_fst).mul
          ((smooth_coordinate 2).continuous.comp continuous_fst))).prodMk continuous_snd))
    exact fun p => ⟨mul_pos hY₁ (coordinate_pos 0 p.1),
      mul_pos hY₂ (mul_pos (coordinate_pos 1 p.1) (coordinate_pos 2 p.1))⟩

lemma amplitude_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ Y₁ Y₂ v : ℝ) (u : Space) :
    amplitude χ T Δ Y₁ Y₂ v u = (DyadicRescale.profile u : ℂ) *
      ShortCoshAmplitude.amplitude χ T Δ (Y₁*u 0) (Y₂*(u 1*u 2)) v := by
  by_cases hu : DyadicRescale.profile u = 0
  · simp [amplitude,hu]
  · simp only [amplitude,coordinate_eq hu]

end DirichletWeylBound.ShortSpatialAmplitude
