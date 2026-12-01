module

public import LeanEval.DirichletWeyl.WeylBoundDraft.WeightedAFEGeometry
public import LeanEval.DirichletWeyl.WeylBoundDraft.CoupledPlusInterior
public import LeanEval.DirichletWeyl.WeylBoundDraft.CoupledMinusDecay

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.WeightedAFECoupledTransforms
open Complex MeasureTheory Set CubicAFEIndex
open scoped ComplexConjugate
variable (T : ℝ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma test_real (p : EisensteinAFE.CubicIndex q) (t : ℝ) :
    conj (WeightedAFEGeometry.test T χ p t)=WeightedAFEGeometry.test T χ p t := by
  simp only [WeightedAFEGeometry.test,map_mul,SpectralTest.lowTest_real,Complex.conj_ofReal,
    GL2AFEWeight.weight_conj χ 1 t (firstArgument_pos p),
    GL2AFEWeight.weight_conj χ 2 t (secondArgument_pos p)]

omit [NeZero q] in
lemma test_even (p : EisensteinAFE.CubicIndex q) (t : ℝ) :
    WeightedAFEGeometry.test T χ p (-t)=WeightedAFEGeometry.test T χ p t := by
  simp only [WeightedAFEGeometry.test,Complex.ofReal_neg,SpectralTest.lowTest_even,GL2AFEWeight.weight_neg]

omit [NeZero q] in
lemma plus_identity (p : EisensteinAFE.CubicIndex q) (X : ℝ) :
    PlusBesselTransform.transform (WeightedAFEGeometry.test T χ p) X=
      CoupledPlusInterior.transform χ T (firstArgument p) (secondArgument p) X := by
  unfold PlusBesselTransform.transform CoupledPlusInterior.transform
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun t => by
    simp only [PlusBesselTransform.kernel,CoupledPlusInterior.integrand,WeightedAFEGeometry.test]
    ring

lemma plus_real (p : EisensteinAFE.CubicIndex q) {X : ℝ} (hX : 0<X) :
    conj (CoupledPlusInterior.transform χ T (firstArgument p) (secondArgument p) X)=
      CoupledPlusInterior.transform χ T (firstArgument p) (secondArgument p) X := by
  rw [←plus_identity]
  exact Complex.conj_eq_iff_im.mpr (PlusBesselTransform.transform_im _
    (fun t => Complex.conj_eq_iff_im.mp (test_real T χ p t)) (test_even T χ p) hX)

omit [NeZero q] in
lemma minus_integrand (p : EisensteinAFE.CubicIndex q) (X t : ℝ) :
    MinusBesselTransform.integrand (WeightedAFEGeometry.test T χ p) X t=
      CoupledMinusDecay.integrand χ T (firstArgument p) (secondArgument p) X t := by
  simp only [MinusBesselTransform.integrand,CoupledMinusDecay.integrand,WeightedAFEGeometry.test]
  ring

omit [NeZero q] in
lemma minus_even (p : EisensteinAFE.CubicIndex q) (X t : ℝ) :
    CoupledMinusDecay.integrand χ T (firstArgument p) (secondArgument p) X (-t)=
      CoupledMinusDecay.integrand χ T (firstArgument p) (secondArgument p) X t := by
  simp only [CoupledMinusDecay.integrand,CoupledMinusDecay.low_integrand_neg,GL2AFEWeight.weight_neg]

/-- The exact half-line/full-line conversion inserts the factor 2/pi. -/
lemma minus_identity (hT : 1≤T) (p : EisensteinAFE.CubicIndex q) {X : ℝ} (hX : 0<X) :
    MinusBesselTransform.transform (WeightedAFEGeometry.test T χ p) X=
      (2/(Real.pi:ℂ))*CoupledMinusDecay.transform χ T (firstArgument p) (secondArgument p) X := by
  have hi := CoupledMinusDecay.integrable_integrand χ hT (firstArgument_pos p) (secondArgument_pos p) hX
  have hn := integral_comp_neg_Ioi 0
    (CoupledMinusDecay.integrand χ T (firstArgument p) (secondArgument p) X)
  simp only [neg_zero,minus_even] at hn
  have hh := integral_add_compl (s:=Ioi (0:ℝ)) measurableSet_Ioi hi
  rw [compl_Ioi,←hn] at hh
  unfold MinusBesselTransform.transform CoupledMinusDecay.transform
  simp_rw [minus_integrand]
  rw [←hh]
  push_cast
  ring

lemma minus_real (p : EisensteinAFE.CubicIndex q) (X : ℝ) :
    conj (CoupledMinusDecay.transform χ T (firstArgument p) (secondArgument p) X)=
      CoupledMinusDecay.transform χ T (firstArgument p) (secondArgument p) X := by
  unfold CoupledMinusDecay.transform
  rw [←integral_conj]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun t => by
    dsimp only
    simp_rw [←minus_integrand]
    exact Complex.conj_eq_iff_im.mpr (MinusBesselTransform.integrand_im _
      (fun t => Complex.conj_eq_iff_im.mp (test_real T χ p t)) X t)

end DirichletWeylBound.WeightedAFECoupledTransforms
