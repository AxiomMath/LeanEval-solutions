module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellTransverseDensity

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.SinhShellDensityFrequency
open AdmissibleShortSinhTransverseRetained SinhShellTransverseDensity

/-- The literal original density is jointly smooth in its transverse H and spectral variables. -/
theorem smooth {q : ℕ}(χ : DirichletCharacter ℂ q)(j l m : ℕ)
    (σ : ℝ){s T Δ b : ℝ}(hs : s^2=1)(hΔ : 1≤Δ)(hDT : Δ≤T)(hb : |b|≤T)
    (Y₁ Y₂ u R : ℝ){r : ℝ}(hr : 0<r)(a : Fin 3→ℝ) :
    ContDiff ℝ ∞ (fun p : ProductMellin.Space 4×ℝ=>density χ j l m σ s T Δ b Y₁ Y₂ u r R p.2 a p.1) := by
  let F := retained χ j l m σ s T Δ b Y₁ Y₂ u r R a
  let G : (ProductMellin.Space 4×ℝ)×ℝ→ℂ := fun p=>osc b p.1.2 r p.2*F (p.1.1,p.2)
  have hF := AdmissibleShortSinhTransverseRetained.smooth χ j l m σ hs hΔ hDT hb Y₁ Y₂ u r R a
  have hreg : ContDiff ℝ ∞ (fun p : (ProductMellin.Space 4×ℝ)×ℝ=>SinhShellMellinPhase.regular (r,p.2)) :=
    SinhShellMellinPhase.smooth_regular.comp (contDiff_const.prodMk contDiff_snd)
  have hphase : ContDiff ℝ ∞ (fun p : (ProductMellin.Space 4×ℝ)×ℝ=>SinhShellSignedPhase.phase b p.1.2 r p.2) :=
    (contDiff_const.mul contDiff_snd).add ((contDiff_snd.comp contDiff_fst).mul hreg)
  have ho : ContDiff ℝ ∞ (fun p : (ProductMellin.Space 4×ℝ)×ℝ=>osc b p.1.2 r p.2) := by
    unfold osc
    apply ContDiff.mul
    · have hc : ContDiff ℝ ∞ (fun p : (ProductMellin.Space 4×ℝ)×ℝ=>-2*p.1.2*Real.log r) :=
        (contDiff_const.mul (contDiff_snd.comp contDiff_fst)).mul contDiff_const
      exact ((Complex.ofRealCLM.contDiff.comp hc).mul contDiff_const).cexp
    · exact ((Complex.ofRealCLM.contDiff.comp hphase).mul contDiff_const).cexp
  have hG : ContDiff ℝ ∞ G := ho.mul
    (hF.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd))
  have he : (fun p : ProductMellin.Space 4×ℝ=>density χ j l m σ s T Δ b Y₁ Y₂ u r R p.2 a p.1)=
      fun p=>∫w : ℝ,G (p,w) := by
    funext p
    exact regularized χ j l m σ s T Δ b Y₁ Y₂ u R p.2 hr a p.1
  rw [he]
  apply JointSmoothIntegral.contDiff_integral_uniform_support volume hG isCompact_Icc
  intro p w hw
  have hz : F (p.1,w)=0 := by
    by_contra hn
    exact hw (AdmissibleShortSinhTransverseRetained.support χ j l m σ s T Δ b Y₁ Y₂ u r R a (subset_closure hn)).2
  simp only [G,hz,mul_zero]

/-- Genuine transverse derivative operators are continuous in the actual spectral frequency. -/
theorem continuous_jet {q : ℕ}(χ : DirichletCharacter ℂ q)(J j l m : ℕ)
    (σ : ℝ){s T Δ b : ℝ}(hs : s^2=1)(hΔ : 1≤Δ)(hDT : Δ≤T)(hb : |b|≤T)
    (Y₁ Y₂ u R : ℝ){r : ℝ}(hr : 0<r)(a : Fin 3→ℝ)(z : ProductMellin.Space 4) :
    Continuous (fun y : ℝ=>iteratedFDeriv ℝ J (density χ j l m σ s T Δ b Y₁ Y₂ u r R y a) z) :=
  ((JointSmoothIntegral.contDiff_partial_jets
    (smooth χ j l m σ hs hΔ hDT hb Y₁ Y₂ u R hr a) J).comp
      (contDiff_const.prodMk contDiff_id)).continuous

end DirichletWeylBound.SinhShellDensityFrequency
