module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspCriticalTransport
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspInteriorGram

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspCriticalGram
open Classical Complex MeasureTheory AllCuspLogPackets AllCuspComplexLogPackets AllCuspMeromorphicPacket
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- Actual original Poincare Gram after crossing the genuine pole at one, with dt/(2pi). -/
lemma gram_eq (i j : SingularCusp χ) (g h : Test) :
    inner ℂ (AllCuspComplexLogPackets.packet χ i g) (AllCuspComplexLogPackets.packet χ j h)=
      ((if i=j then ∫ r,h.val r*conj (g.val r) else 0)+
        (2*Real.pi)⁻¹ • ∫ t : ℝ,kernel χ i j g h ((1/2:ℂ)+I*(t:ℂ)))+
      AllCuspPacketPrincipalParts.residueCoefficient χ i j g h 1 := by
  rw [←AllCuspCriticalTransport.integral_shift χ i j g h]
  exact AllCuspInteriorGram.gram_eq χ i j g h

/-- The actual residual Gram retains the exact selected Fricke channel subtraction after transport. -/
lemma residual_gram_eq (hχ : χ^2≠1) (i j : SingularCusp χ) (g h : Test) :
    inner ℂ (OriginalResidualGenerators.complexGenerator χ hχ i g)
      (OriginalResidualGenerators.complexGenerator χ hχ j h)=
      (((if i=j then ∫ r,h.val r*conj (g.val r) else 0)+
        (2*Real.pi)⁻¹ • ∫ t : ℝ,kernel χ i j g h ((1/2:ℂ)+I*(t:ℂ)))+
        AllCuspPacketPrincipalParts.residueCoefficient χ i j g h 1)-
      (2*Real.pi)⁻¹ • ∫ t : ℝ,inner ℂ
        (OriginalFrickeChannel.standardTransform χ hχ (AllCuspComplexLogPackets.packet χ i g) t)
        (OriginalFrickeChannel.standardTransform χ hχ (AllCuspComplexLogPackets.packet χ j h) t) := by
  rw [←AllCuspCriticalTransport.integral_shift χ i j g h]
  exact AllCuspInteriorGram.residual_gram_eq χ hχ i j g h

end DirichletWeylBound.AllCuspCriticalGram
