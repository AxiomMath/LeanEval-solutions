module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhNearLogKernelIdentity
public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhNearLowWindow
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactIntegralJet

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortSinhNearCompactProfile
open Complex Real Set MeasureTheory ProductMellin
open scoped ContDiff
open AdmissibleShortSinhNearLogKernel
abbrev Integration := ℝ × Spatial

def integrationBox : Set Integration := Icc (-2:ℝ) 2 ×ˢ TriplePhaseIntegral.unitBox

def integrand {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ Y₁ Y₂ s X R c L : ℝ)
    (m : Fin 3→ℝ) (a : BroadUniformLogProfile.Index) (p : (Space 4)×Integration) : ℂ :=
  SinhNearLowWindow.value a L m p.1*(Real.exp (p.1 3):ℂ)*ShortSmallCutoff.cutoff p.2.1*
    kernel χ T Δ Y₁ Y₂ s X R c m ((p.1,p.2.1),p.2.2)

def profile {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ Y₁ Y₂ s X R c L : ℝ)
    (m : Fin 3→ℝ) (a : BroadUniformLogProfile.Index) (z : Space 4) : ℂ :=
  ∫v : Integration,integrand χ T Δ Y₁ Y₂ s X R c L m a (z,v)

lemma smooth_integrand {q : ℕ} (χ : DirichletCharacter ℂ q) {T Δ Y₁ Y₂ : ℝ}
    (hΔ : 1≤Δ) (hDT : Δ≤T) (hY₁ : 0<Y₁) (hY₂ : 0<Y₂)
    (s X R c L : ℝ) (m : Fin 3→ℝ) (a : BroadUniformLogProfile.Index) :
    ContDiff ℝ ∞ (integrand χ T Δ Y₁ Y₂ s X R c L m a) := by
  have he : ContDiff ℝ ∞ (fun p : (Space 4)×Integration=>(Real.exp (p.1 3):ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((Real.contDiff_exp.comp (ProductMellin.contDiff_coordinate 3)).comp contDiff_fst)
  exact (((SinhNearLowWindow.smooth a L m).comp contDiff_fst).mul he |>.mul
    (ShortSmallCutoff.smooth.comp (contDiff_fst.comp contDiff_snd))).mul
    ((AdmissibleShortSinhNearLogKernel.smooth χ hΔ hDT hY₁ hY₂ s X R c m).comp (by fun_prop))

lemma zero_outside {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ Y₁ Y₂ s X R c L : ℝ)
    (m : Fin 3→ℝ) (a : BroadUniformLogProfile.Index) (p : (Space 4)×Integration)
    (hp : p∉BroadLogCutoffFamily.box×ˢintegrationBox) : integrand χ T Δ Y₁ Y₂ s X R c L m a p=0 := by
  by_cases hz : p.1∈BroadLogCutoffFamily.box
  · by_cases hw : p.2.1∈Icc (-2:ℝ) 2
    · have hu : p.2.2∉TriplePhaseIntegral.unitBox := fun hu=>hp ⟨hz,hw,hu⟩
      simp only [integrand,AdmissibleShortSinhNearLogKernel.zero_outside χ T Δ Y₁ Y₂ s X R c m (p.1,p.2.1) hu,mul_zero]
    · have he : ShortSmallCutoff.cutoff p.2.1=0 := by by_contra hn;exact hw (ShortSmallCutoff.support_subset hn)
      simp only [integrand,he,mul_zero,zero_mul]
  · have he : SinhNearLowWindow.value a L m p.1=0 := by by_contra hn;exact hz (SinhNearLowWindow.support a L m hn)
    simp only [integrand,he,zero_mul]

lemma compact_integrationBox : IsCompact integrationBox :=
  isCompact_Icc.prod (ProductMellin.isCompact_box _ _)

lemma smooth_profile {q : ℕ} (χ : DirichletCharacter ℂ q) {T Δ Y₁ Y₂ : ℝ}
    (hΔ : 1≤Δ) (hDT : Δ≤T) (hY₁ : 0<Y₁) (hY₂ : 0<Y₂)
    (s X R c L : ℝ) (m : Fin 3→ℝ) (a : BroadUniformLogProfile.Index) :
    ContDiff ℝ ∞ (profile χ T Δ Y₁ Y₂ s X R c L m a) :=
  (JointSmoothIntegral.hasFTaylorSeries_integral_compact volume
    (smooth_integrand χ hΔ hDT hY₁ hY₂ s X R c L m a)
    (ProductMellin.isCompact_box _ _) compact_integrationBox
    (zero_outside χ T Δ Y₁ Y₂ s X R c L m a)).contDiff

lemma support_profile {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ Y₁ Y₂ s X R c L : ℝ)
    (m : Fin 3→ℝ) (a : BroadUniformLogProfile.Index) :
    Function.support (profile χ T Δ Y₁ Y₂ s X R c L m a)⊆BroadLogCutoffFamily.box := by
  intro z hz
  by_contra hn
  exact hz (integral_eq_zero_of_ae (by filter_upwards [] with v;exact zero_outside χ T Δ Y₁ Y₂ s X R c L m a (z,v) (fun h=>hn h.1)))
end DirichletWeylBound.AdmissibleShortSinhNearCompactProfile
