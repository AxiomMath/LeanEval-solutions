module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AFEWeightedLowExceptional
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalLowSpectralWeight
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalUnifiedCubicAFE

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AFEWeightedLowCanonical
open Complex
open scoped ComplexConjugate

lemma weight_conj {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (j : ℕ) (lam : ℝ)
    {x : ℝ} (hx : 0<x) : conj (OriginalUnifiedCubicAFE.weight χ j lam x)=
      OriginalUnifiedCubicAFE.weight χ j lam x := by
  unfold OriginalUnifiedCubicAFE.weight
  split_ifs
  · exact GL2AFEWeight.weight_conj χ j _ hx
  · exact AFEComplexExceptionalWeight.weight_conj χ j _ hx

/-- Literal canonical-order transform factors by the correct ordinary or exceptional AFE weight. -/
theorem transform {q : ℕ} [NeZero q] (T : ℝ) (hT : 0<T) (χ : DirichletCharacter ℂ q)
    (j : ℕ) (hj : 1≤j) (x : ℝ) (hx : 0<x) {lam : ℝ} (hlam : 0<lam) :
    OriginalPoincareBessel.transform (Complex.sqrt (1/4-(lam:ℂ))) 1 (OriginalKLAFEWeightedLow.seed T χ j x)=
      OriginalPoincareBessel.transform (Complex.sqrt (1/4-(lam:ℂ))) 1 (OriginalKLLowTest.seed T)*
        OriginalUnifiedCubicAFE.weight χ j lam x := by
  by_cases h : 1/4≤lam
  · rw [OrdinaryMaassParameter.canonical_order h,OriginalKLAFEWeightedLow.transform T hT χ j hj x hx,
      OriginalKLLowTest.transform T hT]
    simp only [AFEWeightedLowPacket.packet,OriginalUnifiedCubicAFE.weight,ite_eq_left h]
  · have he : lam≤1/4 := le_of_not_ge h
    have hν : |ExceptionalMaassParameter.parameter lam|<1 :=
      (ExceptionalMaassParameter.abs_parameter_lt_half hlam he).trans (by norm_num)
    rw [ExceptionalMaassParameter.canonical_order he,AFEWeightedLowExceptional.transform T hT χ j hj x hx hν,
      OriginalKLLowTestExceptional.transform T hT hν]
    simp only [OriginalUnifiedCubicAFE.weight,ite_eq_right h]

/-- Both actual original seeds give the true harmonic multiplier times the two unified AFE weights. -/
theorem product {q : ℕ} [NeZero q] (T : ℝ) (hT : 0<T) (χ : DirichletCharacter ℂ q)
    (j k : ℕ) (hj : 1≤j) (hk : 1≤k) (x y : ℝ) (hx : 0<x) (hy : 0<y)
    {lam : ℝ} (hlam : 0<lam) :
    OriginalPoincareBessel.transform (Complex.sqrt (1/4-(lam:ℂ))) 1 (OriginalKLAFEWeightedLow.seed T χ j x)*
      conj (OriginalPoincareBessel.transform (Complex.sqrt (1/4-(lam:ℂ))) 1 (OriginalKLAFEWeightedLow.seed T χ k y))=
      (OriginalLowSpectralWeight.weight T lam:ℂ)*OriginalUnifiedCubicAFE.weight χ j lam x*
        OriginalUnifiedCubicAFE.weight χ k lam y := by
  rw [transform T hT χ j hj x hx hlam,transform T hT χ k hk y hy hlam,map_mul,weight_conj χ k lam hy]
  calc
    _ = (OriginalPoincareBessel.transform (Complex.sqrt (1/4-(lam:ℂ))) 1 (OriginalKLLowTest.seed T)*
        conj (OriginalPoincareBessel.transform (Complex.sqrt (1/4-(lam:ℂ))) 1 (OriginalKLLowTest.seed T)))*
          OriginalUnifiedCubicAFE.weight χ j lam x*OriginalUnifiedCubicAFE.weight χ k lam y := by ring
    _ = _ := by rw [Complex.mul_conj',←Complex.ofReal_pow,OriginalLowSpectralWeight.norm_sq T hT hlam]

end DirichletWeylBound.AFEWeightedLowCanonical
