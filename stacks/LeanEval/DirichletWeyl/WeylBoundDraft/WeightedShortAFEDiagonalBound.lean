module

public import LeanEval.DirichletWeyl.WeylBoundDraft.WeightedShortAFEDiagonalSpectral
public import LeanEval.DirichletWeyl.WeylBoundDraft.CubicAFECollision
public import LeanEval.DirichletWeyl.WeylBoundDraft.L1SeriesInterchange
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortDiagonalMoment
public import Mathlib.Topology.Algebra.InfiniteSum.Real

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.WeightedShortAFEDiagonalBound
open Complex MeasureTheory Set CubicAFEIndex CubicAFECollision
variable (T Δ:ℝ) (hΔ:1≤Δ) (hT:Δ^2≤T) {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q)

/-- The exact diagonal contribution of the full factor-four weighted trace. -/
def term (p:EisensteinAFE.CubicIndex q) : ℂ :=
  2*WeightedShortAFEGeometry.twist χ p*WeightedShortAFEGeometry.diagonal T Δ χ p/(denominator p:ℂ)

omit [NeZero q] in
/-- This is exactly the diagonal part of the original factor-four even arithmetic geometry. -/
lemma term_eq (p:EisensteinAFE.CubicIndex q) : term T Δ χ p=
    (4/(denominator p:ℂ))*(WeightedShortAFEGeometry.twist χ p*WeightedShortAFEGeometry.diagonal T Δ χ p/2) := by
  unfold term
  ring

/-- The collision spectral integrand retains the coprime d and actual character norm. -/
def spectralTerm (p:Index q) (t:ℝ) : ℂ :=
  (2*WeightedShortAFEGeometry.twist χ (lift p)/(denominator (lift p):ℂ))*WeightedShortAFEDiagonalSpectral.kernel T Δ χ (lift p) t

omit [NeZero q] in
lemma off_collision (p:EisensteinAFE.CubicIndex q) (hp:right p≠left p) : term T Δ χ p=0 := by
  simp [term,WeightedShortAFEGeometry.diagonal,hp]

omit [NeZero q] in
lemma norm_twist_le (p:EisensteinAFE.CubicIndex q) : ‖WeightedShortAFEGeometry.twist χ p‖≤1 := by
  rw [WeightedShortAFEGeometry.twist,norm_mul,norm_conj]
  exact (mul_le_mul_of_nonneg_right (χ.norm_le_one _) (norm_nonneg _)).trans (by simpa using χ.norm_le_one _)

include hΔ hT in
lemma integrable_spectralTerm (p:Index q) : IntegrableOn (spectralTerm T Δ χ p) (Ioi 0) :=
  (WeightedShortAFEDiagonalSpectral.integrable_kernel T Δ hΔ hT χ (lift p)).const_mul _

include hΔ hT in
lemma lift_term (p:Index q) : term T Δ χ (lift p)=
    (2/Real.pi^2:ℂ)*(∫t:ℝ in Ioi 0,spectralTerm T Δ χ p t) := by
  rw [term,WeightedShortAFEDiagonalSpectral.diagonal_eq T Δ hΔ hT χ (lift p),ite_eq_left (collision p)]
  simp only [spectralTerm,integral_const_mul]
  ring

omit [NeZero q] in
lemma norm_spectralTerm_le (p:Index q) (t:ℝ) :
    ‖spectralTerm T Δ χ p t‖≤2*(‖AdmissibleShortTest.test T Δ (t:ℂ)‖*|t|)*DiagonalWeightSum.term χ t (natIndex p) := by
  have hd := denominator_pos (lift p)
  rw [spectralTerm,norm_mul,norm_div,norm_mul,norm_ofNat,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd]
  calc
    _ ≤ (2/denominator (lift p))*(‖AdmissibleShortTest.test T Δ (t:ℂ)‖*|t| *
        ‖GL2AFEWeight.weight χ 1 t (firstArgument (lift p))‖*
        ‖GL2AFEWeight.weight χ 2 t (secondArgument (lift p))‖) := by
      apply mul_le_mul _ (WeightedShortAFEDiagonalSpectral.norm_kernel_le T Δ χ (lift p) t) (norm_nonneg _) (by positivity)
      exact div_le_div_of_nonneg_right (by nlinarith [norm_twist_le χ (lift p)]) hd.le
    _ = _ := by rw [←CubicAFECollision.term_eq χ t p];ring

lemma finite_norm_le (s:Finset (Index q)) (t:ℝ) :
    (∑p∈s,‖spectralTerm T Δ χ p t‖)≤2*(‖AdmissibleShortTest.test T Δ (t:ℂ)‖*|t|)*DiagonalWeightSum.diagonalSum χ t := by
  calc
    _ ≤ ∑p∈s,2*(‖AdmissibleShortTest.test T Δ (t:ℂ)‖*|t|)*DiagonalWeightSum.term χ t (natIndex p) :=
      Finset.sum_le_sum (fun p _=>norm_spectralTerm_le T Δ χ p t)
    _ = 2*(‖AdmissibleShortTest.test T Δ (t:ℂ)‖*|t|)*(∑p∈s,DiagonalWeightSum.term χ t (natIndex p)) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (((summable_weight χ t).sum_le_tsum s (fun _ _=>DiagonalWeightSum.term_nonneg χ t _)).trans (tsum_weight_le χ t)) (by positivity)

include hΔ hT in
/-- Finite sums of actual spectral L1 masses are controlled by the true diagonal moment. -/
lemma finite_integral_norm_le
    (hM:Integrable (fun t:ℝ=>‖AdmissibleShortTest.test T Δ (t:ℂ)‖*|t| *DiagonalWeightSum.diagonalSum χ t))
    (s:Finset (Index q)) :
    (∑p∈s,∫t:ℝ in Ioi 0,‖spectralTerm T Δ χ p t‖)≤2*AdmissibleShortDiagonalMoment.moment χ T Δ := by
  have hI := hM.const_mul 2
  calc
    _ = ∫t:ℝ in Ioi 0,∑p∈s,‖spectralTerm T Δ χ p t‖ :=
      (integral_finsetSum s (fun p _=>(integrable_spectralTerm T Δ hΔ hT χ p).norm)).symm
    _ ≤ ∫t:ℝ in Ioi 0,2*(‖AdmissibleShortTest.test T Δ (t:ℂ)‖*|t| *DiagonalWeightSum.diagonalSum χ t) := by
      apply integral_mono_ae (integrable_finsetSum _ (fun p _=>(integrable_spectralTerm T Δ hΔ hT χ p).norm)) hI.integrableOn
      exact Filter.Eventually.of_forall fun t => (finite_norm_le T Δ χ s t).trans_eq (by ring)
    _ ≤ ∫t:ℝ,2*(‖AdmissibleShortTest.test T Δ (t:ℂ)‖*|t| *DiagonalWeightSum.diagonalSum χ t) := by
      apply setIntegral_le_integral hI
      exact Filter.Eventually.of_forall fun t => by
        have hd := DiagonalMoment.diagonalSum_nonneg χ t
        positivity
    _ = _ := by rw [integral_const_mul];rfl

include hΔ hT in
lemma summable_integral_norm
    (hM:Integrable (fun t:ℝ=>‖AdmissibleShortTest.test T Δ (t:ℂ)‖*|t| *DiagonalWeightSum.diagonalSum χ t)) :
    Summable (fun p:Index q=>∫t:ℝ in Ioi 0,‖spectralTerm T Δ χ p t‖) :=
  summable_of_sum_le (fun _=>integral_nonneg (fun _=>norm_nonneg _)) (finite_integral_norm_le T Δ hΔ hT χ hM)

include hΔ hT in
lemma tsum_integral_norm_le
    (hM:Integrable (fun t:ℝ=>‖AdmissibleShortTest.test T Δ (t:ℂ)‖*|t| *DiagonalWeightSum.diagonalSum χ t)) :
    (∑'p:Index q,∫t:ℝ in Ioi 0,‖spectralTerm T Δ χ p t‖)≤2*AdmissibleShortDiagonalMoment.moment χ T Δ :=
  (summable_integral_norm T Δ hΔ hT χ hM).tsum_le_of_sum_le (finite_integral_norm_le T Δ hΔ hT χ hM)

include hΔ hT in
lemma norm_lift_le (p:Index q) : ‖term T Δ χ (lift p)‖≤
    (2/Real.pi^2)*(∫t:ℝ in Ioi 0,‖spectralTerm T Δ χ p t‖) := by
  rw [lift_term T Δ hΔ hT χ p,norm_mul]
  have hc : ‖(2/Real.pi^2:ℂ)‖=(2/Real.pi^2:ℝ) := by
    simp only [norm_div,norm_ofNat,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  rw [hc]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)

include hΔ hT in
lemma summable_norm
    (hM:Integrable (fun t:ℝ=>‖AdmissibleShortTest.test T Δ (t:ℂ)‖*|t| *DiagonalWeightSum.diagonalSum χ t)) :
    Summable (fun p:EisensteinAFE.CubicIndex q=>‖term T Δ χ p‖) := by
  apply (summable_lift_iff (fun p=>‖term T Δ χ p‖) (fun p hp=>by rw [off_collision T Δ χ p hp,norm_zero])).mp
  exact ((summable_integral_norm T Δ hΔ hT χ hM).mul_left (2/Real.pi^2)).of_nonneg_of_le
    (fun _=>norm_nonneg _) (norm_lift_le T Δ hΔ hT χ)

include hΔ hT in
/-- Absolute diagonal arithmetic mass is bounded by the true spectral diagonal moment. -/
lemma tsum_norm_le
    (hM:Integrable (fun t:ℝ=>‖AdmissibleShortTest.test T Δ (t:ℂ)‖*|t| *DiagonalWeightSum.diagonalSum χ t)) :
    (∑'p:EisensteinAFE.CubicIndex q,‖term T Δ χ p‖)≤(4/Real.pi^2)*AdmissibleShortDiagonalMoment.moment χ T Δ := by
  rw [←tsum_lift (fun p=>‖term T Δ χ p‖) (fun p hp=>by rw [off_collision T Δ χ p hp,norm_zero])]
  have hs := (summable_integral_norm T Δ hΔ hT χ hM).mul_left (2/Real.pi^2)
  calc
    _ ≤ ∑'p:Index q,(2/Real.pi^2)*(∫t:ℝ in Ioi 0,‖spectralTerm T Δ χ p t‖) :=
      (hs.of_nonneg_of_le (fun _=>norm_nonneg _) (norm_lift_le T Δ hΔ hT χ)).tsum_le_tsum
        (norm_lift_le T Δ hΔ hT χ) hs
    _ = (2/Real.pi^2)*(∑'p:Index q,∫t:ℝ in Ioi 0,‖spectralTerm T Δ χ p t‖) := tsum_mul_left
    _ ≤ (2/Real.pi^2)*(2*AdmissibleShortDiagonalMoment.moment χ T Δ) :=
      mul_le_mul_of_nonneg_left (tsum_integral_norm_le T Δ hΔ hT χ hM) (by positivity)
    _ = _ := by ring

include hΔ hT in
/-- True diagonal sum/integral exchange follows from the proved absolute L1 masses. -/
lemma integral_identity
    (hM:Integrable (fun t:ℝ=>‖AdmissibleShortTest.test T Δ (t:ℂ)‖*|t| *DiagonalWeightSum.diagonalSum χ t)) :
    (∑'p:EisensteinAFE.CubicIndex q,term T Δ χ p)=
      (2/Real.pi^2:ℂ)*(∫t:ℝ in Ioi 0,∑'p:Index q,spectralTerm T Δ χ p t) := by
  rw [←tsum_lift (term T Δ χ) (off_collision T Δ χ)]
  simp_rw [lift_term T Δ hΔ hT χ]
  rw [tsum_mul_left]
  congr 1
  exact (hasSum_integral_of_summable_integral_norm (integrable_spectralTerm T Δ hΔ hT χ)
    (summable_integral_norm T Δ hΔ hT χ hM)).tsum_eq

include hΔ hT in
/-- Actual arithmetic diagonal normalization is exactly four over pi squared. -/
lemma lift_term_four (p:Index q) : term T Δ χ (lift p)=
    (4/Real.pi^2:ℂ)*(WeightedShortAFEGeometry.twist χ (lift p)/(denominator (lift p):ℂ))*
      (∫t:ℝ in Ioi 0,WeightedShortAFEDiagonalSpectral.kernel T Δ χ (lift p) t) := by
  rw [lift_term T Δ hΔ hT χ p]
  simp only [spectralTerm,integral_const_mul]
  ring

include hΔ hT in
lemma integrable_spectral_sum
    (hM:Integrable (fun t:ℝ=>‖AdmissibleShortTest.test T Δ (t:ℂ)‖*|t| *DiagonalWeightSum.diagonalSum χ t)) :
    IntegrableOn (fun t:ℝ=>∑'p:Index q,spectralTerm T Δ χ p t) (Ioi 0) :=
  L1SeriesInterchange.integrable_sum _ (integrable_spectralTerm T Δ hΔ hT χ)
    (summable_integral_norm T Δ hΔ hT χ hM)

include hΔ hT in
lemma ae_summable_spectral
    (hM:Integrable (fun t:ℝ=>‖AdmissibleShortTest.test T Δ (t:ℂ)‖*|t| *DiagonalWeightSum.diagonalSum χ t)) :
    ∀ᵐt:ℝ ∂volume.restrict (Ioi 0),Summable (fun p:Index q=>‖spectralTerm T Δ χ p t‖) :=
  L1SeriesInterchange.ae_summable_norm _ (integrable_spectralTerm T Δ hΔ hT χ)
    (summable_integral_norm T Δ hΔ hT χ hM)

include hΔ hT in
/-- Exact factor-four infinite diagonal formula; all exchanges follow from genuine L1 summability. -/
lemma integral_identity_four
    (hM:Integrable (fun t:ℝ=>‖AdmissibleShortTest.test T Δ (t:ℂ)‖*|t| *DiagonalWeightSum.diagonalSum χ t)) :
    (∑'p:EisensteinAFE.CubicIndex q,term T Δ χ p)=
      (4/Real.pi^2:ℂ)*(∫t:ℝ in Ioi 0,∑'p:Index q,
        (WeightedShortAFEGeometry.twist χ (lift p)/(denominator (lift p):ℂ))*
          WeightedShortAFEDiagonalSpectral.kernel T Δ χ (lift p) t) := by
  rw [integral_identity T Δ hΔ hT χ hM]
  have he (p:Index q) (t:ℝ) : spectralTerm T Δ χ p t=
      2*((WeightedShortAFEGeometry.twist χ (lift p)/(denominator (lift p):ℂ))*
        WeightedShortAFEDiagonalSpectral.kernel T Δ χ (lift p) t) := by unfold spectralTerm;ring
  simp_rw [he,tsum_mul_left]
  rw [integral_const_mul]
  ring

end DirichletWeylBound.WeightedShortAFEDiagonalBound
