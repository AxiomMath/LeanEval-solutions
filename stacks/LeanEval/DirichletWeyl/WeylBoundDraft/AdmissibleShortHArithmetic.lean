module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortDyadicPoisson
public import LeanEval.DirichletWeyl.WeylBoundDraft.HActualMellin

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortHArithmetic
open Complex HOctantPoisson CompleteCharacterSumH
open scoped FourierTransform

/-- The original sign prefactor left after the complete-sum normalization. -/
def multiplier {q : ℕ}(χ : DirichletCharacter ℂ q)(b : Bool) : ℂ := if b then 1 else χ (-1)

def phase {q r : ℕ}[NeZero q][NeZero r](b : Bool)(m : Frequency) : ℂ :=
  ZMod.stdAddChar (((if b then -(m 0) else m 0)*m 1*m 2 : ℤ):ZMod (q*r))

def coefficient {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(b : Bool)(m : Frequency)(r : ℕ) : ℂ :=
  if (m 0).natAbs.Coprime r then H χ (if b then -(m 0 : ZMod q) else (m 0)) (m 1) (m 2) r else 0

lemma multiplier_sq {q : ℕ}(χ : DirichletCharacter ℂ q)(b : Bool) : multiplier χ b*multiplier χ b=1 := by
  cases b
  · exact HWeightedPoisson.character_neg_one_sq χ
  · simp [multiplier]

/-- Test-independent complete-sum to H normalization, retaining complement nonunit vanishing. -/
lemma coefficient_phase {q r : ℕ}[NeZero q][NeZero r](χ : DirichletCharacter ℂ q)(hχ : χ.IsPrimitive)
    (b : Bool)(m : Frequency) :
    coefficient χ b m r*phase (q:=q) (r:=r) b m =
      ((q*r:ℕ):ℂ)*(q:ℂ)*multiplier χ b*AdmissibleShortDyadicPoisson.dualCoefficient (r:=r) χ b m := by
  cases b
  · simp only [coefficient,phase,multiplier,AdmissibleShortDyadicPoisson.dualCoefficient,Bool.false_eq_true,ite_false]
    rw [indicator_H_int_eq_completeSum χ hχ]
    have he : ZMod.stdAddChar (((-(m 0)*m 1*m 2):ℤ):ZMod (q*r))*
        ZMod.stdAddChar (((m 0*m 1*m 2):ℤ):ZMod (q*r))=(1:ℂ) := by
      simpa only [Int.cast_neg,Int.cast_mul,neg_mul] using
        HWeightedPoisson.phase_cancel ((m 0*m 1*m 2:ℤ):ZMod (q*r))
    calc
      _ = (((q*r:ℕ):ℂ)*(q:ℂ)*χ (-1)*CompleteCharacterSum.completeSum χ (m 0) (m 1) (m 2))*
        (ZMod.stdAddChar (((-(m 0)*m 1*m 2):ℤ):ZMod (q*r))*
          ZMod.stdAddChar (((m 0*m 1*m 2):ℤ):ZMod (q*r))) := by ring
      _ = _ := by rw [he,mul_one]
  · have h := indicator_H_int_eq_completeSum (r:=r) χ hχ (-(m 0)) (m 1) (m 2)
    simp only [Int.natAbs_neg,neg_neg,Int.cast_neg] at h
    simp only [coefficient,phase,multiplier,AdmissibleShortDyadicPoisson.dualCoefficient,ite_true]
    rw [h]
    have he : ZMod.stdAddChar (((m 0*m 1*m 2):ℤ):ZMod (q*r))*
        ZMod.stdAddChar (((-(m 0)*m 1*m 2):ℤ):ZMod (q*r))=(1:ℂ) := by
      simpa only [Int.cast_neg,Int.cast_mul,neg_mul,neg_neg] using
        HWeightedPoisson.phase_cancel ((-(m 0)*m 1*m 2:ℤ):ZMod (q*r))
    calc
      _ = (((q*r:ℕ):ℂ)*(q:ℂ)*χ (-1)*CompleteCharacterSum.completeSum χ (-(m 0:ZMod (q*r))) (m 1) (m 2))*
        (ZMod.stdAddChar (((m 0*m 1*m 2):ℤ):ZMod (q*r))*
          ZMod.stdAddChar (((-(m 0)*m 1*m 2):ℤ):ZMod (q*r))) := by ring
      _ = _ := by rw [he,mul_one];ring

/-- The actual NEW Poisson term has the essential factor κ/(q*c²), including its external1/c. -/
theorem term_eq_H {q r : ℕ}[NeZero q][NeZero r](χ : DirichletCharacter ℂ q)(hχ : χ.IsPrimitive)
    (b : Bool)(T Δ d : ℝ)(n : DyadicSeries.Scale)(m : Frequency) :
    AdmissibleShortDyadicPoisson.term (r:=r) χ T Δ d n b m =
      multiplier χ b/((q:ℂ)*((q*r:ℕ):ℂ)^2)*
        (coefficient χ b m r*phase (q:=q) (r:=r) b m*
          𝓕 (AdmissibleShortDyadicWeight.weight χ T Δ d ((q*r:ℕ):ℝ) n b)
            (MultidimensionalPoisson.latticePoint 3 (((q*r:ℕ):ℝ)⁻¹) m)) := by
  have hq : (q:ℂ)≠0 := by exact_mod_cast NeZero.ne q
  have hc : ((q*r:ℕ):ℂ)≠0 := by exact_mod_cast NeZero.ne (q*r)
  rw [coefficient_phase χ hχ]
  unfold AdmissibleShortDyadicPoisson.term
  symm
  calc
    _ = (multiplier χ b*multiplier χ b)*
      ((AdmissibleShortDyadicPoisson.dualCoefficient (r:=r) χ b m*
        𝓕 (AdmissibleShortDyadicWeight.weight χ T Δ d ((q*r:ℕ):ℝ) n b)
          (MultidimensionalPoisson.latticePoint 3 (((q*r:ℕ):ℝ)⁻¹) m))/((q*r:ℕ):ℂ)) := by field_simp
    _ = _ := by rw [multiplier_sq,one_mul]

/-- The normalized arithmetic term genuinely vanishes on complement nonunits. -/
lemma term_eq_zero_nonunit {q r : ℕ}[NeZero q][NeZero r](χ : DirichletCharacter ℂ q)(hχ : χ.IsPrimitive)
    (b : Bool)(T Δ d : ℝ)(n : DyadicSeries.Scale)(m : Frequency)(hm : ¬(m 0).natAbs.Coprime r) :
    AdmissibleShortDyadicPoisson.term (r:=r) χ T Δ d n b m=0 := by
  rw [term_eq_H χ hχ]
  simp only [coefficient,hm,ite_false,zero_mul,mul_zero]

end DirichletWeylBound.AdmissibleShortHArithmetic
