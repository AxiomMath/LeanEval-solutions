module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspPacketInteriorTransport

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspInteriorGram
open Classical Complex MeasureTheory AllCuspLogPackets AllCuspComplexLogPackets AllCuspMeromorphicPacket
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma normalized_integral_shift (i j : SingularCusp χ) (g h : Test) :
    (2*Real.pi)⁻¹ • (∫ t : ℝ,kernel χ i j g h ((5/4:ℂ)+I*(t:ℂ)))=
      (2*Real.pi)⁻¹ • (∫ t : ℝ,kernel χ i j g h ((3/4:ℂ)+I*(t:ℂ)))+
        AllCuspPacketPrincipalParts.residueCoefficient χ i j g h 1 := by
  have hshift := sub_eq_iff_eq_add.mp (AllCuspPacketInteriorTransport.integral_shift χ i j g h)
  have hc : (2*Real.pi)⁻¹ • ((2*Real.pi:ℂ)*AllCuspPacketPrincipalParts.residueCoefficient χ i j g h 1)=
      AllCuspPacketPrincipalParts.residueCoefficient χ i j g h 1 := by
    rw [Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_mul,Complex.ofReal_ofNat]
    field_simp
  rw [hshift,smul_add,hc,add_comm]

/-- Actual original Poincare Gram after crossing the genuine pole at one, with dt/(2pi). -/
lemma gram_eq (i j : SingularCusp χ) (g h : Test) :
    inner ℂ (AllCuspComplexLogPackets.packet χ i g) (AllCuspComplexLogPackets.packet χ j h)=
      ((if i=j then ∫ r,h.val r*conj (g.val r) else 0)+
        (2*Real.pi)⁻¹ • ∫ t : ℝ,kernel χ i j g h ((3/4:ℂ)+I*(t:ℂ)))+
      AllCuspPacketPrincipalParts.residueCoefficient χ i j g h 1 := by
  have H := AllCuspContinuedGram.gram_eq χ i j g h (by norm_num : (1:ℝ)<5/4)
  simp_rw [←kernel_line] at H
  norm_num only [Complex.ofReal_div,Complex.ofReal_ofNat] at H
  rw [normalized_integral_shift] at H
  simpa only [add_assoc] using H

/-- The actual residual Gram retains the exact selected Fricke channel subtraction after transport. -/
lemma residual_gram_eq (hχ : χ^2≠1) (i j : SingularCusp χ) (g h : Test) :
    inner ℂ (OriginalResidualGenerators.complexGenerator χ hχ i g)
      (OriginalResidualGenerators.complexGenerator χ hχ j h)=
      (((if i=j then ∫ r,h.val r*conj (g.val r) else 0)+
        (2*Real.pi)⁻¹ • ∫ t : ℝ,kernel χ i j g h ((3/4:ℂ)+I*(t:ℂ)))+
        AllCuspPacketPrincipalParts.residueCoefficient χ i j g h 1)-
      (2*Real.pi)⁻¹ • ∫ t : ℝ,inner ℂ
        (OriginalFrickeChannel.standardTransform χ hχ (AllCuspComplexLogPackets.packet χ i g) t)
        (OriginalFrickeChannel.standardTransform χ hχ (AllCuspComplexLogPackets.packet χ j h) t) := by
  have H := AllCuspContinuedGram.residual_gram_eq χ hχ i j g h (by norm_num : (1:ℝ)<5/4)
  simp_rw [←kernel_line] at H
  norm_num only [Complex.ofReal_div,Complex.ofReal_ofNat] at H
  rw [normalized_integral_shift] at H
  simpa only [add_assoc] using H

end DirichletWeylBound.AllCuspInteriorGram
