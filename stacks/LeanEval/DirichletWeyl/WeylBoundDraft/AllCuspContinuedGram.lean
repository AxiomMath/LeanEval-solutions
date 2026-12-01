module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspScatteringContinuation
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspMellinNormalization

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspContinuedGram
open Classical Complex MeasureTheory AllCuspLogPackets AllCuspScatteringContinuation
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma integral_eq (i j : SingularCusp χ) (g h : AllCuspComplexLogPackets.Test)
    {σ : ℝ} (hσ : 1 < σ) :
    (∫ t : ℝ,AllCuspMellinNormalization.angularPair g h σ t*continued χ i j ((σ:ℂ)+I*(t:ℂ)))=
      ∫ t : ℝ,AllCuspMellinNormalization.angularPair g h σ t*
        AllCuspMellinSeries.scattering χ i j ((σ:ℂ)+I*(t:ℂ)) := by
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun t=>congrArg
    (fun z : ℂ=>AllCuspMellinNormalization.angularPair g h σ t*z)
    (continued_eq_scattering χ i j (by simpa using hσ)))

/-- The actual original-domain Gram is paired with the genuine continued scattering matrix. -/
theorem gram_eq (i j : SingularCusp χ) (g h : AllCuspComplexLogPackets.Test)
    {σ : ℝ} (hσ : 1 < σ) :
    inner ℂ (AllCuspComplexLogPackets.packet χ i g) (AllCuspComplexLogPackets.packet χ j h)=
      (if i=j then ∫ r, h.val r*conj (g.val r) else 0)+
      (2*Real.pi)⁻¹ • ∫ t, AllCuspMellinNormalization.angularPair g h σ t*
        continued χ j i ((σ:ℂ)+I*(t:ℂ)) := by
  rw [integral_eq χ j i g h hσ,←AllCuspPacketGram.gram_eq_inner]
  exact AllCuspMellinNormalization.gram_eq χ i j g h hσ

/-- The true residual pairing retains exactly the selected-channel subtraction. -/
theorem residual_gram_eq (hχ : χ^2≠1) (i j : SingularCusp χ) (g h : AllCuspComplexLogPackets.Test)
    {σ : ℝ} (hσ : 1 < σ) :
    inner ℂ (OriginalResidualGenerators.complexGenerator χ hχ i g)
      (OriginalResidualGenerators.complexGenerator χ hχ j h)=
      ((if i=j then ∫ r, h.val r*conj (g.val r) else 0)+
        (2*Real.pi)⁻¹ • ∫ t, AllCuspMellinNormalization.angularPair g h σ t*
          continued χ j i ((σ:ℂ)+I*(t:ℂ))) -
      (2*Real.pi)⁻¹ • ∫ t : ℝ, inner ℂ
        (OriginalFrickeChannel.standardTransform χ hχ (AllCuspComplexLogPackets.packet χ i g) t)
        (OriginalFrickeChannel.standardTransform χ hχ (AllCuspComplexLogPackets.packet χ j h) t) := by
  rw [integral_eq χ j i g h hσ,←AllCuspResidualGram.gram_eq_generator_inner]
  exact AllCuspMellinNormalization.residual_gram_eq χ hχ i j g h hσ

end DirichletWeylBound.AllCuspContinuedGram
