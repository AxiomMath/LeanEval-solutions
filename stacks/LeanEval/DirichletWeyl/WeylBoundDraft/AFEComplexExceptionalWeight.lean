module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GL2ExtendedHolomorphy
public import LeanEval.DirichletWeyl.WeylBoundDraft.ExceptionalAFEWeight

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AFEComplexExceptionalWeight
open Complex MeasureTheory
open scoped ComplexConjugate

lemma point_imaginary (ν : ℝ) : GL2ComplexWeight.point (I*(ν:ℂ))=
    ExceptionalAFEWeight.centralPoint (-ν) := by
  unfold GL2ComplexWeight.point ExceptionalAFEWeight.centralPoint
  simp [←mul_assoc]

lemma pairRatio {q : ℕ} (χ : DirichletCharacter ℂ q) (ν : ℝ) (z : ℂ) :
    GL2ComplexWeight.pairRatio χ (I*(ν:ℂ)) z=ExceptionalAFEWeight.pairRatio χ ν z := by
  have hm : GL2ComplexWeight.point (-(I*(ν:ℂ)))=ExceptionalAFEWeight.centralPoint ν := by
    simpa only [ofReal_neg,mul_neg,neg_neg] using point_imaginary (-ν)
  unfold GL2ComplexWeight.pairRatio GL2ComplexWeight.reciprocalGammaFactor
  rw [point_imaginary,hm]
  unfold ExceptionalAFEWeight.pairRatio
  ring

/-- The actual complex spectral weight is exactly the exceptional AFE integral. -/
theorem weight {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (ν x : ℝ) :
    GL2ComplexWeight.weight χ j (I*(ν:ℂ)) x=ExceptionalAFEWeight.weight χ j ν x := by
  simp only [GL2ComplexWeight.weight,GL2ComplexWeight.scaledJet,GL2ComplexWeight.scaledIntegrand,
    GL2AFEWeightDerivative.multiplier_zero,one_mul,GL2ComplexWeight.integrand,pairRatio,
    ExceptionalAFEWeight.weight,ExceptionalAFEWeight.integrand,VerticalContour.verticalIntegral,AFEWeight.line]

lemma pairRatio_conj {q : ℕ} (χ : DirichletCharacter ℂ q) (ν : ℝ) (z : ℂ) :
    ExceptionalAFEWeight.pairRatio χ ν (conj z)=conj (ExceptionalAFEWeight.pairRatio χ ν z) := by
  simp only [ExceptionalAFEWeight.pairRatio,map_mul,map_div₀,←gammaFactor_conj,map_add,
    ExceptionalAFEWeight.centralPoint,map_div₀,map_ofNat,map_one,conj_ofReal]

lemma integrand_conj {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (ν : ℝ)
    {x : ℝ} (hx : 0<x) (z : ℂ) :
    ExceptionalAFEWeight.integrand χ j ν x (conj z)=conj (ExceptionalAFEWeight.integrand χ j ν x z) := by
  have hp : (x:ℂ)^(-conj z)=conj ((x:ℂ)^(-z)) := by
    simpa only [conj_ofReal,map_neg,conj_conj] using
      (Complex.conj_cpow (x:ℂ) (-conj z)
        (by rw [Complex.arg_ofReal_of_nonneg hx.le];exact Real.pi_ne_zero.symm))
  rw [ExceptionalAFEWeight.integrand,ExceptionalAFEWeight.integrand,hp,pairRatio_conj]
  simp only [map_div₀,map_mul,map_pow,←Complex.exp_conj,map_natCast]

lemma weight_conj {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (ν : ℝ)
    {x : ℝ} (hx : 0<x) : conj (ExceptionalAFEWeight.weight χ j ν x)=ExceptionalAFEWeight.weight χ j ν x := by
  unfold ExceptionalAFEWeight.weight VerticalContour.verticalIntegral
  rw [map_mul,conj_ofReal,←integral_conj]
  congr 1
  change (∫v : ℝ,conj (ExceptionalAFEWeight.integrand χ j ν x (AFEWeight.line 2 v)))=
    ∫v : ℝ,ExceptionalAFEWeight.integrand χ j ν x (AFEWeight.line 2 v)
  calc
    _ = ∫v : ℝ,ExceptionalAFEWeight.integrand χ j ν x (AFEWeight.line 2 (-v)) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun v => by
        dsimp only
        rw [←integrand_conj χ j ν hx,GL2AFEWeight.line_conj]
    _ = _ := integral_neg_eq_self (fun v : ℝ => ExceptionalAFEWeight.integrand χ j ν x (AFEWeight.line 2 v)) volume

end DirichletWeylBound.AFEComplexExceptionalWeight
