module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspMellinGram
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspResidualGram

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspMellinNormalization
open Classical Complex MeasureTheory AllCuspLogPackets AllCuspMellinSeries
open ReflectedFourierPair OffCuspMellinMultiplier
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- Literal reflected Mellin transform product in angular frequency t. -/
def angularPair (g h : AllCuspComplexLogPackets.Test) (σ t : ℝ) : ℂ :=
  spectralPair g.val h.val (σ-1/2) (t/(2*Real.pi))

lemma integral_angular (i j : SingularCusp χ) (g h : AllCuspComplexLogPackets.Test) (σ : ℝ) :
    (∫ ξ, spectralPair g.val h.val (σ-1/2) ξ*scattering χ i j (line σ ξ)) =
      (2*Real.pi)⁻¹ • ∫ t, angularPair g h σ t*scattering χ i j ((σ:ℂ)+I*(t:ℂ)) := by
  have hpos : 0 < 2*Real.pi := by positivity
  have H := Measure.integral_comp_mul_left
    (fun t : ℝ=>angularPair g h σ t*scattering χ i j ((σ:ℂ)+I*(t:ℂ))) (2*Real.pi)
  rw [abs_of_pos (inv_pos.mpr hpos)] at H
  simpa only [angularPair,mul_div_cancel_left₀ _ hpos.ne',line] using H

/-- The actual all-cusp Mellin Gram has the same dt/(2*pi) convention as the selected channel. -/
theorem gram_eq (i j : SingularCusp χ) (g h : AllCuspComplexLogPackets.Test)
    {σ : ℝ} (hσ : 1 < σ) :
    AllCuspPacketGram.gram χ i j g h=(if i=j then ∫ r, h.val r*conj (g.val r) else 0)+
      (2*Real.pi)⁻¹ • ∫ t, angularPair g h σ t*scattering χ j i ((σ:ℂ)+I*(t:ℂ)) := by
  rw [AllCuspMellinGram.gram_eq χ i j g h hσ,integral_angular]

/-- Actual residual Gram: full all-cusp Mellin contribution minus exactly the selected channel. -/
theorem residual_gram_eq (hχ : χ^2≠1) (i j : SingularCusp χ) (g h : AllCuspComplexLogPackets.Test)
    {σ : ℝ} (hσ : 1 < σ) :
    AllCuspResidualGram.gram χ hχ i j g h=
      ((if i=j then ∫ r, h.val r*conj (g.val r) else 0)+
        (2*Real.pi)⁻¹ • ∫ t, angularPair g h σ t*scattering χ j i ((σ:ℂ)+I*(t:ℂ))) -
      (2*Real.pi)⁻¹ • ∫ t : ℝ, inner ℂ
        (OriginalFrickeChannel.standardTransform χ hχ (AllCuspComplexLogPackets.packet χ i g) t)
        (OriginalFrickeChannel.standardTransform χ hχ (AllCuspComplexLogPackets.packet χ j h) t) := by
  rw [AllCuspResidualGram.gram_eq_spectral_subtraction,gram_eq χ i j g h hσ]

end DirichletWeylBound.AllCuspMellinNormalization
