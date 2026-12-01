module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactLogMellin
public import LeanEval.DirichletWeyl.WeylBoundDraft.MellinScaling
public import Mathlib.Tactic

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CompactLogSpectrumIntegrable
open Complex Real MeasureTheory ProductMellin
open scoped ContDiff FourierTransform

/-- Actual compact smooth logarithmic densities have integrable vertical spectra. -/
lemma transform {d : ℕ} {g : Space d→ℂ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (ρ : Fin d→ℝ) : Integrable (fun t : Space d=>CompactLogMellin.transform g (verticalLine ρ t)) := by
  let G : SchwartzMap (Space d) ℂ := (CompactLogMellin.compact_weighted hgc ρ).toSchwartzMap
    (CompactLogMellin.contDiff_weighted hg ρ)
  simp_rw [CompactLogMellin.transform_verticalLine]
  exact (𝓕 G).integrable.comp_smul (inv_ne_zero (by positivity : (2*Real.pi:ℝ)≠0))

/-- The literal physical scale factor preserves integrability with its exact norm. -/
lemma physical {d : ℕ} (L : Fin d→ℝ) (hL : ∀i,0<L i)
    {g : Space d→ℂ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (ρ : Fin d→ℝ) :
    Integrable (fun t : Space d=>MellinScaling.factor L (verticalLine ρ t)*
      CompactLogMellin.transform g (verticalLine ρ t)) := by
  have hi := transform hg hgc ρ
  have hc : Continuous (fun t : Space d=>MellinScaling.factor L (verticalLine ρ t)) := by
    unfold MellinScaling.factor verticalLine
    fun_prop
  apply (hi.norm.const_mul (∏i,L i^(ρ i))).mono' (hc.aestronglyMeasurable.mul hi.aestronglyMeasurable)
  filter_upwards [] with t
  simp only [Pi.mul_apply]
  rw [norm_mul,MellinScaling.norm_factor L hL]

end DirichletWeylBound.CompactLogSpectrumIntegrable
