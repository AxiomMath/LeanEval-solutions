module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellOriginalEnvelope
public import LeanEval.DirichletWeyl.WeylBoundDraft.AnisotropicPhysicalKernel

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.SinhShellPhysicalSpectrum
open ProductMellin

/-- Genuine smoothness of the fixed-cutoff scalar coefficient in all five real frequencies. -/
lemma coefficient_smooth {P : Type*}(F : UniformLogProfileFamily P)(p : P)(ρ : Fin 4→ℝ)
    {K : ℝ}(hK : 0<K){q : ℕ}(χ : DirichletCharacter ℂ q)(j l m : ℕ)(σ : ℝ)
    {s T Δ b : ℝ}(hs : s^2=1)(hΔ : 1≤Δ)(hDT : Δ≤T)(hb : |b|≤T)
    (Y₁ Y₂ u R U : ℝ){r : ℝ}(hr : 0<r)(a : Fin 3→ℝ) :
    ContDiff ℝ ∞ (fun z : Space 4×ℝ=>SinhShellCoefficientMass.coefficient F p
      (PositiveIntervalCutoff.cutoff (1/K) K) χ j l m σ s T Δ b Y₁ Y₂ u r R U a (verticalLine ρ z.1) z.2) := by
  let η := PositiveIntervalCutoff.cutoff (1/K) K
  have hη : ContDiff ℝ ∞ η := PositiveIntervalCutoff.contDiff _ _
  have hηsupp : Function.support η⊆Icc (Real.exp (Real.log ((1/K)/2))) (Real.exp (Real.log (2*K))) := by
    rw [Real.exp_log (by positivity : 0<(1/K)/2),Real.exp_log (by positivity : 0<2*K)]
    exact PositiveIntervalCutoff.support (by positivity) hK
  have hk := ScalarMellinPhaseSup.smooth hη hηsupp (-2*Real.pi*σ*U)
  let G : Space 4×ℝ→ℂ := fun z=>SinhShellBroadDensityMass.weighted F p ρ χ j l m σ s T Δ b Y₁ Y₂ u r R z.2 a z.1
  have hG : ContDiff ℝ ∞ G := SinhShellBroadDensityMass.smooth F p ρ χ j l m σ hs hΔ hDT hb Y₁ Y₂ u R hr a
  have hz (z : Space 4)(y : ℝ)(hz : z∉F.supportSet) : G (z,y)=0 := by
    change SinhShellBroadDensityMass.weighted F p ρ χ j l m σ s T Δ b Y₁ Y₂ u r R y a z=0
    apply image_eq_zero_of_notMem_tsupport
    exact fun hn=>hz (SinhShellBroadDensityMass.support F p ρ χ j l m σ s T Δ b Y₁ Y₂ u r R y a hn)
  have hm : ContDiff ℝ ∞ (fun z : Space 4×ℝ=>SinhShellBroadMellinMass.mellin F p χ j l m σ s T Δ b Y₁ Y₂ u r R a (verticalLine ρ z.1) z.2) := by
    simp_rw [SinhShellBroadMellinMass.mellin_eq_fourier]
    exact JointFourierJetMass.smooth hG F.compact hz
  exact (contDiff_const.mul (hk.comp contDiff_snd)).mul hm

/-- Literal physical Mellin spectrum of the original uncut shell, with exact dilation powers. -/
def spectrum {P : Type*}(F : UniformLogProfileFamily P)(p : P)(L ρ : Fin 4→ℝ)
    {q : ℕ}(χ : DirichletCharacter ℂ q)(j l m : ℕ)
    (σ s T Δ b Y₁ Y₂ u r R x : ℝ)(a : Fin 3→ℝ)(t : Space 4) : ℂ :=
  MellinScaling.factor L (verticalLine ρ t)*
    CompactLogMellin.transform (SinhShellOriginalSeparation.original F p χ j l m σ s T Δ b Y₁ Y₂ u r R x a) (verticalLine ρ t)

/-- Actual shifted synthesis gives the exact untruncated physical kernel spectrum. -/
lemma spectrum_eq {P : Type*}(F : UniformLogProfileFamily P)(p : P)(L ρ : Fin 4→ℝ)(K : ℝ)
    {q : ℕ}(χ : DirichletCharacter ℂ q)(j l m : ℕ)
    (σ s T Δ b Y₁ Y₂ u r R x U : ℝ)(a : Fin 3→ℝ)
    (hsyn : ∀v : Fin 4→ℂ,
      CompactLogMellin.transform (SinhShellOriginalSeparation.original F p χ j l m σ s T Δ b Y₁ Y₂ u r R x a) v=
        ∫y : ℝ,ShortMellinSeparation.character (x/U) y*
          SinhShellCoefficientMass.coefficient F p (PositiveIntervalCutoff.cutoff (1/K) K)
            χ j l m σ s T Δ b Y₁ Y₂ u r R U a (CubicPhaseMellin.shift v (-y)) y) :
    spectrum F p L ρ χ j l m σ s T Δ b Y₁ Y₂ u r R x a=
      AnisotropicPhysicalKernel.spectrum L
        (SinhShellCoefficientMass.coefficient F p (PositiveIntervalCutoff.cutoff (1/K) K)
          χ j l m σ s T Δ b Y₁ Y₂ u r R U a) ρ (x/U) := by
  funext t
  simp only [spectrum,AnisotropicPhysicalKernel.spectrum,hsyn]

end DirichletWeylBound.SinhShellPhysicalSpectrum
