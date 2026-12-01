module

public import LeanEval.DirichletWeyl.WeylBoundDraft.WeightedShortAFEGeometry
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortTransform

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.WeightedShortAFECoupledTransforms
open Complex MeasureTheory Set CubicAFEIndex
open scoped ComplexConjugate
variable (T Δ : ℝ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma test_real (p : EisensteinAFE.CubicIndex q) (t : ℝ) :
    conj (WeightedShortAFEGeometry.test T Δ χ p t)=WeightedShortAFEGeometry.test T Δ χ p t := by
  simp only [WeightedShortAFEGeometry.test,AdmissibleShortTest.real_eq,SpectralTest.shortTest_real,
    map_mul,Complex.conj_ofReal,GL2AFEWeight.weight_conj χ 1 t (firstArgument_pos p),
    GL2AFEWeight.weight_conj χ 2 t (secondArgument_pos p)]

omit [NeZero q] in
lemma test_even (p : EisensteinAFE.CubicIndex q) (t : ℝ) :
    WeightedShortAFEGeometry.test T Δ χ p (-t)=WeightedShortAFEGeometry.test T Δ χ p t := by
  simp only [WeightedShortAFEGeometry.test,Complex.ofReal_neg,AdmissibleShortTest.even,GL2AFEWeight.weight_neg]

omit [NeZero q] in
lemma plus_identity (p : EisensteinAFE.CubicIndex q) (X : ℝ) :
    PlusBesselTransform.transform (WeightedShortAFEGeometry.test T Δ χ p) X=
      AdmissibleShortTransform.transform χ false T Δ (firstArgument p) (secondArgument p) X := by
  simp only [PlusBesselTransform.transform,AdmissibleShortTransform.transform,Bool.false_eq_true,ite_false]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with t
  simp only [PlusBesselTransform.kernel,AdmissibleShortCoupled.integrand,AdmissibleShortKernel.kernel,
    ShortBesselPolynomial.bessel,Bool.false_eq_true,ite_false,WeightedShortAFEGeometry.test]
  ring

lemma plus_real (p : EisensteinAFE.CubicIndex q) {X : ℝ} (hX : 0<X) :
    conj (AdmissibleShortTransform.transform χ false T Δ (firstArgument p) (secondArgument p) X)=
      AdmissibleShortTransform.transform χ false T Δ (firstArgument p) (secondArgument p) X := by
  rw [←plus_identity]
  exact Complex.conj_eq_iff_im.mpr (PlusBesselTransform.transform_im _
    (fun t => Complex.conj_eq_iff_im.mp (test_real T Δ χ p t)) (test_even T Δ χ p) hX)

omit [NeZero q] in
lemma minus_integrand (p : EisensteinAFE.CubicIndex q) (X t : ℝ) :
    MinusBesselTransform.integrand (WeightedShortAFEGeometry.test T Δ χ p) X t=
      AdmissibleShortTransform.minusIntegrand χ T Δ (firstArgument p) (secondArgument p) X t := by
  simp only [MinusBesselTransform.integrand,AdmissibleShortTransform.minusIntegrand,WeightedShortAFEGeometry.test]
  ring

omit [NeZero q] in
lemma minus_even (p : EisensteinAFE.CubicIndex q) (X t : ℝ) :
    AdmissibleShortTransform.minusIntegrand χ T Δ (firstArgument p) (secondArgument p) X (-t)=
      AdmissibleShortTransform.minusIntegrand χ T Δ (firstArgument p) (secondArgument p) X t := by
  simp only [AdmissibleShortTransform.minusIntegrand,MinusBesselTransform.integrand,GL2AFEWeight.weight_neg,
    Complex.ofReal_neg,mul_neg,BesselK.K_neg_order,Real.sinh_neg,AdmissibleShortTest.even]
  ring

/-- NEWshort raw MINUS already includes the full-line 2/pi normalization. -/
lemma minus_identity (hΔ : 1≤Δ) (hDT : Δ≤T) (p : EisensteinAFE.CubicIndex q) {X : ℝ} (hX : 0<X) :
    MinusBesselTransform.transform (WeightedShortAFEGeometry.test T Δ χ p) X=
      AdmissibleShortTransform.transform χ true T Δ (firstArgument p) (secondArgument p) X := by
  have hi := AdmissibleShortTransform.integrable_minus χ hΔ hDT (firstArgument_pos p) (secondArgument_pos p) hX
  have hn := integral_comp_neg_Ioi 0
    (AdmissibleShortTransform.minusIntegrand χ T Δ (firstArgument p) (secondArgument p) X)
  simp only [neg_zero,minus_even] at hn
  have hh := integral_add_compl (s:=Ioi (0:ℝ)) measurableSet_Ioi hi
  rw [compl_Ioi,←hn] at hh
  unfold MinusBesselTransform.transform AdmissibleShortTransform.transform
  simp only [ite_true]
  simp_rw [minus_integrand]
  rw [←hh]
  push_cast
  ring

lemma minus_real (p : EisensteinAFE.CubicIndex q) (X : ℝ) :
    conj (AdmissibleShortTransform.transform χ true T Δ (firstArgument p) (secondArgument p) X)=
      AdmissibleShortTransform.transform χ true T Δ (firstArgument p) (secondArgument p) X := by
  simp only [AdmissibleShortTransform.transform,ite_true,map_mul,map_div₀,map_ofNat,Complex.conj_ofReal]
  congr 1
  rw [←integral_conj]
  apply integral_congr_ae
  filter_upwards [] with t
  simp_rw [←minus_integrand]
  exact Complex.conj_eq_iff_im.mpr (MinusBesselTransform.integrand_im _
    (fun t => Complex.conj_eq_iff_im.mp (test_real T Δ χ p t)) X t)

end DirichletWeylBound.WeightedShortAFECoupledTransforms
