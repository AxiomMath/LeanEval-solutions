module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhNearLogAmplitude
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortLogPacketJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortZeroPacketIdentity
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSpatialAmplitude

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortSinhNearJointAmplitude
open Complex Real Set ProductMellin
open scoped ContDiff
abbrev Chart := Space 4 × ℝ
abbrev Spatial := Space 3

def amplitude {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ)
    (T Δ Y₁ Y₂ X R : ℝ) (p : Chart × Spatial) : ℂ :=
  AdmissibleShortSinhNearLogAmplitude.amplitude χ l m T Δ
    (Y₁*RescaledMinusJets.coord 0 p.2) (Y₂*(RescaledMinusJets.coord 1 p.2*RescaledMinusJets.coord 2 p.2)) X R p.1

/-- Exact logarithmic packet representation of each original Gaussian center. -/
lemma logJet_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ)
    {Δ y₁ y₂ : ℝ} (hΔ : Δ≠0) (hy₁ : 0<y₁) (hy₂ : 0<y₂) (s T b v : ℝ) :
    AdmissibleShortLogPacket.logJet χ 0 l m s T Δ b (Real.log y₁,(Real.log y₂,Δ*v))=
      AdmissibleShortPacketEnvelope.normalizedJet χ 0 l m s T Δ b y₁ y₂ v := by
  rw [AdmissibleShortLogPacket.logJet_eq_normalized]
  simp only [Real.exp_log hy₁,Real.exp_log hy₂,mul_div_cancel_left₀ v hΔ,pow_zero,div_one]

/-- Genuine joint smoothness in log-H, fixed w, and all spatial integration variables;
both original centers T and -T are retained. -/
lemma smooth {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ) {T Δ Y₁ Y₂ : ℝ}
    (hΔ : 1≤Δ) (hDT : Δ≤T) (hY₁ : 0<Y₁) (hY₂ : 0<Y₂) (X R : ℝ) :
    ContDiff ℝ ∞ (amplitude χ l m T Δ Y₁ Y₂ X R) := by
  let y₁ := fun p : Chart×Spatial=>Y₁*RescaledMinusJets.coord 0 p.2
  let y₂ := fun p : Chart×Spatial=>Y₂*(RescaledMinusJets.coord 1 p.2*RescaledMinusJets.coord 2 p.2)
  let v := fun p : Chart×Spatial=>(R/X)*AdmissibleShortSinhNearLogAmplitude.shape p.1
  have hy₁ (p : Chart×Spatial) : 0<y₁ p := mul_pos hY₁ (RescaledMinusJets.coord_pos _ _)
  have hy₂ (p : Chart×Spatial) : 0<y₂ p := mul_pos hY₂ (mul_pos (RescaledMinusJets.coord_pos _ _) (RescaledMinusJets.coord_pos _ _))
  have hys₁ : ContDiff ℝ ∞ y₁ := contDiff_const.mul ((RescaledMinusJets.contDiff_coord 0).comp contDiff_snd)
  have hys₂ : ContDiff ℝ ∞ y₂ := contDiff_const.mul (((RescaledMinusJets.contDiff_coord 1).comp contDiff_snd).mul
    ((RescaledMinusJets.contDiff_coord 2).comp contDiff_snd))
  have hv : ContDiff ℝ ∞ v := contDiff_const.mul (AdmissibleShortSinhNearLogAmplitude.smooth_shape.comp contDiff_fst)
  let g := fun p : Chart×Spatial=>(Real.log (y₁ p),(Real.log (y₂ p),Δ*v p))
  have hg : ContDiff ℝ ∞ g := (hys₁.log (fun p=>(hy₁ p).ne')).prodMk
    ((hys₂.log (fun p=>(hy₂ p).ne')).prodMk (contDiff_const.mul hv))
  have hT : 0≤T := by linarith
  have hc (b : ℝ) (hb : |b|≤T) : ContDiff ℝ ∞ (fun p : Chart×Spatial=>
      ShortPacketIdentity.centerPhase (-1) b (v p)*AdmissibleShortLogPacket.logJet χ 0 l m (-1) T Δ b (g p)) := by
    apply ContDiff.mul
    · unfold ShortPacketIdentity.centerPhase
      exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hv)).cexp
    · exact (AdmissibleShortLogPacket.contDiff_logJet χ 0 l m (by norm_num) hΔ hDT hb).comp hg
  have hh := (hc T (by simp only [abs_of_nonneg hT,le_refl])).add
    (hc (-T) (by simp only [abs_neg,abs_of_nonneg hT,le_refl]))
  convert hh using 1
  funext p
  dsimp only [amplitude,AdmissibleShortSinhNearLogAmplitude.amplitude]
  rw [AdmissibleShortZeroPacketIdentity.jet_two_packets χ l m hΔ hDT (hy₁ p) (hy₂ p)]
  dsimp only [g]
  rw [logJet_eq χ l m (by linarith : Δ≠0) (hy₁ p) (hy₂ p),
    logJet_eq χ l m (by linarith : Δ≠0) (hy₁ p) (hy₂ p)]

/-- The spatial variables do not enter the uniform log-H/w derivative constant. -/
theorem exists_middle_bound {K : Set (Space 4)} (hK : IsCompact K) (N l m : ℕ) :
    ∃ C : ℝ,0<C ∧ ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ Y₁ Y₂ X R : ℝ),
      1≤Δ → Δ≤T → 0<Y₁ → 0<Y₂ → 0<X → 0<R → T/(64*Real.pi)≤X →
      ∀j≤N,∀p∈K×ˢIcc (-2:ℝ) 2,∀u : Spatial,
      ‖iteratedFDeriv ℝ j (fun p=>amplitude χ l m T Δ Y₁ Y₂ X R (p,u)) p‖≤C*(1+R)^j := by
  obtain ⟨C,hC,hb⟩ := AdmissibleShortSinhNearLogAmplitude.exists_middle_bound hK N l m
  refine ⟨C,hC,?_⟩
  intro q χ T Δ Y₁ Y₂ X R hΔ hDT hY₁ hY₂ hX hR hTX j hj p hp u
  exact hb χ T Δ _ _ X R hΔ hDT (mul_pos hY₁ (RescaledMinusJets.coord_pos _ _))
    (mul_pos hY₂ (mul_pos (RescaledMinusJets.coord_pos _ _) (RescaledMinusJets.coord_pos _ _))) hX hR hTX j hj p hp
end DirichletWeylBound.AdmissibleShortSinhNearJointAmplitude
