module

public import LeanEval.DirichletWeyl.WeylBoundDraft.WeightedAFEDiagonalSpectral
public import LeanEval.DirichletWeyl.WeylBoundDraft.CubicAFECollision
public import LeanEval.DirichletWeyl.WeylBoundDraft.DiagonalMoment
public import Mathlib.Topology.Algebra.InfiniteSum.Real

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.WeightedAFEDiagonalBound
open Complex MeasureTheory Set CubicAFEIndex CubicAFECollision
variable (T:ℝ) (hT:0<T) {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q)

/-- The exact diagonal contribution of the full factor-four weighted trace. -/
def term (p:EisensteinAFE.CubicIndex q) : ℂ :=
  2*WeightedAFEGeometry.twist χ p*WeightedAFEGeometry.diagonal T χ p/(denominator p:ℂ)

/-- The collision spectral integrand retains the coprime d and actual character norm. -/
def spectralTerm (p:Index q) (t:ℝ) : ℂ :=
  (2*WeightedAFEGeometry.twist χ (lift p)/(denominator (lift p):ℂ))*WeightedAFEDiagonalSpectral.kernel T χ (lift p) t

omit [NeZero q] in
lemma off_collision (p:EisensteinAFE.CubicIndex q) (hp:right p≠left p) : term T χ p=0 := by
  simp [term,WeightedAFEGeometry.diagonal,hp]

omit [NeZero q] in
lemma norm_twist_le (p:EisensteinAFE.CubicIndex q) : ‖WeightedAFEGeometry.twist χ p‖≤1 := by
  rw [WeightedAFEGeometry.twist,norm_mul,norm_conj]
  exact (mul_le_mul_of_nonneg_right (χ.norm_le_one _) (norm_nonneg _)).trans (by simpa using χ.norm_le_one _)

include hT in
lemma integrable_spectralTerm (p:Index q) : IntegrableOn (spectralTerm T χ p) (Ioi 0) :=
  (WeightedAFEDiagonalSpectral.integrable_kernel T hT χ (lift p)).const_mul _

include hT in
lemma lift_term (p:Index q) : term T χ (lift p)=
    (2/Real.pi^2:ℂ)*(∫t:ℝ in Ioi 0,spectralTerm T χ p t) := by
  rw [term,WeightedAFEDiagonalSpectral.diagonal_eq T hT χ (lift p),ite_eq_left (collision p)]
  simp only [spectralTerm,integral_const_mul]
  ring

omit [NeZero q] in
lemma norm_spectralTerm_le (p:Index q) (t:ℝ) :
    ‖spectralTerm T χ p t‖≤2*(‖SpectralTest.lowTest T (t:ℂ)‖*|t|)*DiagonalWeightSum.term χ t (natIndex p) := by
  have hd := denominator_pos (lift p)
  rw [spectralTerm,norm_mul,norm_div,norm_mul,norm_ofNat,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd]
  calc
    _ ≤ (2/denominator (lift p))*(‖SpectralTest.lowTest T (t:ℂ)‖*|t| *
        ‖GL2AFEWeight.weight χ 1 t (firstArgument (lift p))‖*
        ‖GL2AFEWeight.weight χ 2 t (secondArgument (lift p))‖) := by
      apply mul_le_mul _ (WeightedAFEDiagonalSpectral.norm_kernel_le T χ (lift p) t) (norm_nonneg _) (by positivity)
      exact div_le_div_of_nonneg_right (by nlinarith [norm_twist_le χ (lift p)]) hd.le
    _ = _ := by rw [←CubicAFECollision.term_eq χ t p];ring

lemma finite_norm_le (s:Finset (Index q)) (t:ℝ) :
    (∑p∈s,‖spectralTerm T χ p t‖)≤2*(‖SpectralTest.lowTest T (t:ℂ)‖*|t|)*DiagonalWeightSum.diagonalSum χ t := by
  calc
    _ ≤ ∑p∈s,2*(‖SpectralTest.lowTest T (t:ℂ)‖*|t|)*DiagonalWeightSum.term χ t (natIndex p) :=
      Finset.sum_le_sum (fun p _=>norm_spectralTerm_le T χ p t)
    _ = 2*(‖SpectralTest.lowTest T (t:ℂ)‖*|t|)*(∑p∈s,DiagonalWeightSum.term χ t (natIndex p)) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (((summable_weight χ t).sum_le_tsum s (fun _ _=>DiagonalWeightSum.term_nonneg χ t _)).trans (tsum_weight_le χ t)) (by positivity)

include hT in
/-- Finite sums of actual spectral L1 masses are controlled by the true diagonal moment. -/
lemma finite_integral_norm_le
    (hM:Integrable (fun t:ℝ=>‖SpectralTest.lowTest T (t:ℂ)‖*|t| *DiagonalWeightSum.diagonalSum χ t))
    (s:Finset (Index q)) :
    (∑p∈s,∫t:ℝ in Ioi 0,‖spectralTerm T χ p t‖)≤2*DiagonalMoment.lowMoment χ T := by
  have hI := hM.const_mul 2
  calc
    _ = ∫t:ℝ in Ioi 0,∑p∈s,‖spectralTerm T χ p t‖ :=
      (integral_finsetSum s (fun p _=>(integrable_spectralTerm T hT χ p).norm)).symm
    _ ≤ ∫t:ℝ in Ioi 0,2*(‖SpectralTest.lowTest T (t:ℂ)‖*|t| *DiagonalWeightSum.diagonalSum χ t) := by
      apply integral_mono_ae (integrable_finsetSum _ (fun p _=>(integrable_spectralTerm T hT χ p).norm)) hI.integrableOn
      exact Filter.Eventually.of_forall fun t => (finite_norm_le T χ s t).trans_eq (by ring)
    _ ≤ ∫t:ℝ,2*(‖SpectralTest.lowTest T (t:ℂ)‖*|t| *DiagonalWeightSum.diagonalSum χ t) := by
      apply setIntegral_le_integral hI
      exact Filter.Eventually.of_forall fun t => by
        have hd := DiagonalMoment.diagonalSum_nonneg χ t
        positivity
    _ = _ := by rw [integral_const_mul];rfl

include hT in
lemma summable_integral_norm
    (hM:Integrable (fun t:ℝ=>‖SpectralTest.lowTest T (t:ℂ)‖*|t| *DiagonalWeightSum.diagonalSum χ t)) :
    Summable (fun p:Index q=>∫t:ℝ in Ioi 0,‖spectralTerm T χ p t‖) :=
  summable_of_sum_le (fun _=>integral_nonneg (fun _=>norm_nonneg _)) (finite_integral_norm_le T hT χ hM)

include hT in
lemma tsum_integral_norm_le
    (hM:Integrable (fun t:ℝ=>‖SpectralTest.lowTest T (t:ℂ)‖*|t| *DiagonalWeightSum.diagonalSum χ t)) :
    (∑'p:Index q,∫t:ℝ in Ioi 0,‖spectralTerm T χ p t‖)≤2*DiagonalMoment.lowMoment χ T :=
  (summable_integral_norm T hT χ hM).tsum_le_of_sum_le (finite_integral_norm_le T hT χ hM)

include hT in
lemma norm_lift_le (p:Index q) : ‖term T χ (lift p)‖≤
    (2/Real.pi^2)*(∫t:ℝ in Ioi 0,‖spectralTerm T χ p t‖) := by
  rw [lift_term T hT χ p,norm_mul]
  have hc : ‖(2/Real.pi^2:ℂ)‖=(2/Real.pi^2:ℝ) := by
    simp only [norm_div,norm_ofNat,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  rw [hc]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)

include hT in
lemma summable_norm
    (hM:Integrable (fun t:ℝ=>‖SpectralTest.lowTest T (t:ℂ)‖*|t| *DiagonalWeightSum.diagonalSum χ t)) :
    Summable (fun p:EisensteinAFE.CubicIndex q=>‖term T χ p‖) := by
  apply (summable_lift_iff (fun p=>‖term T χ p‖) (fun p hp=>by rw [off_collision T χ p hp,norm_zero])).mp
  exact ((summable_integral_norm T hT χ hM).mul_left (2/Real.pi^2)).of_nonneg_of_le
    (fun _=>norm_nonneg _) (norm_lift_le T hT χ)

include hT in
/-- Absolute diagonal arithmetic mass is bounded by the true spectral diagonal moment. -/
lemma tsum_norm_le
    (hM:Integrable (fun t:ℝ=>‖SpectralTest.lowTest T (t:ℂ)‖*|t| *DiagonalWeightSum.diagonalSum χ t)) :
    (∑'p:EisensteinAFE.CubicIndex q,‖term T χ p‖)≤(4/Real.pi^2)*DiagonalMoment.lowMoment χ T := by
  rw [←tsum_lift (fun p=>‖term T χ p‖) (fun p hp=>by rw [off_collision T χ p hp,norm_zero])]
  have hs := (summable_integral_norm T hT χ hM).mul_left (2/Real.pi^2)
  calc
    _ ≤ ∑'p:Index q,(2/Real.pi^2)*(∫t:ℝ in Ioi 0,‖spectralTerm T χ p t‖) :=
      (hs.of_nonneg_of_le (fun _=>norm_nonneg _) (norm_lift_le T hT χ)).tsum_le_tsum
        (norm_lift_le T hT χ) hs
    _ = (2/Real.pi^2)*(∑'p:Index q,∫t:ℝ in Ioi 0,‖spectralTerm T χ p t‖) := tsum_mul_left
    _ ≤ (2/Real.pi^2)*(2*DiagonalMoment.lowMoment χ T) :=
      mul_le_mul_of_nonneg_left (tsum_integral_norm_le T hT χ hM) (by positivity)
    _ = _ := by ring

include hT in
/-- True diagonal sum/integral exchange follows from the proved absolute L1 masses. -/
lemma integral_identity
    (hM:Integrable (fun t:ℝ=>‖SpectralTest.lowTest T (t:ℂ)‖*|t| *DiagonalWeightSum.diagonalSum χ t)) :
    (∑'p:EisensteinAFE.CubicIndex q,term T χ p)=
      (2/Real.pi^2:ℂ)*(∫t:ℝ in Ioi 0,∑'p:Index q,spectralTerm T χ p t) := by
  rw [←tsum_lift (term T χ) (off_collision T χ)]
  simp_rw [lift_term T hT χ]
  rw [tsum_mul_left]
  congr 1
  exact (hasSum_integral_of_summable_integral_norm (integrable_spectralTerm T hT χ)
    (summable_integral_norm T hT χ hM)).tsum_eq

/-- Uniform actual collision diagonal bound, with no extra conductor power or positivity premise. -/
theorem exists_bound (η:ℝ) (hη:0<η) :
    ∃C:ℝ,0<C ∧ ∀(q:ℕ) [NeZero q] (χ:DirichletCharacter ℂ q) (T:ℝ),1≤T →
      Summable (fun p:EisensteinAFE.CubicIndex q=>‖term T χ p‖) ∧
      (∑'p:EisensteinAFE.CubicIndex q,‖term T χ p‖)≤C*(q:ℝ)^η*T^3 := by
  let θ:ℝ := min η 1
  have hθ : 0<θ := lt_min hη zero_lt_one
  have hθη : θ≤η := min_le_left _ _
  have hθ1 : θ≤1 := min_le_right _ _
  obtain ⟨A,hA,hb⟩ := DiagonalMoment.exists_low_diagonal_bound θ hθ hθ1
  refine ⟨(4/Real.pi^2)*A,by positivity,?_⟩
  intro q inst χ T hT
  have hT0 : 0<T := zero_lt_one.trans_le hT
  obtain ⟨hM,hMbound⟩ := hb q χ T hT
  refine ⟨summable_norm T hT0 χ hM,?_⟩
  have hq : (1:ℝ)≤q := by exact_mod_cast NeZero.one_le (n:=q)
  have hqpow := Real.rpow_le_rpow_of_exponent_le hq hθη
  have hTpow : T^(2+θ)≤T^3 := by
    simpa using Real.rpow_le_rpow_of_exponent_le hT (show 2+θ≤(3:ℝ) by linarith)
  calc
    _ ≤ (4/Real.pi^2)*DiagonalMoment.lowMoment χ T := tsum_norm_le T hT0 χ hM
    _ ≤ (4/Real.pi^2)*(A*(q:ℝ)^θ*T^(2+θ)) := mul_le_mul_of_nonneg_left hMbound (by positivity)
    _ ≤ (4/Real.pi^2)*(A*(q:ℝ)^η*T^3) := by gcongr
    _ = _ := by ring

/-- The actual diagonal alone already has the conductor/height scale allowed by the LOW selected-moment target. -/
theorem exists_selected_scale : ∃B:ℝ,2<B ∧ ∀η:ℝ,0<η → ∃C:ℝ,0<C ∧
    ∀(q:ℕ) [NeZero q] (χ:DirichletCharacter ℂ q) (T:ℝ),1≤T →
      ‖∑'p:EisensteinAFE.CubicIndex q,term T χ p‖≤C*(q:ℝ)^(1+η)*T^B := by
  refine ⟨3,by norm_num,?_⟩
  intro η hη
  obtain ⟨C,hC,hb⟩ := exists_bound η hη
  refine ⟨C,hC,?_⟩
  intro q inst χ T hT
  obtain ⟨hs,hn⟩ := hb q χ T hT
  have hq : (1:ℝ)≤q := by exact_mod_cast NeZero.one_le (n:=q)
  have hqpow : (q:ℝ)^η≤(q:ℝ)^(1+η) := Real.rpow_le_rpow_of_exponent_le hq (by linarith)
  calc
    _ ≤ ∑'p:EisensteinAFE.CubicIndex q,‖term T χ p‖ := norm_tsum_le_tsum_norm hs
    _ ≤ C*(q:ℝ)^η*T^3 := hn
    _ ≤ C*(q:ℝ)^(1+η)*T^3 := by gcongr
    _ = _ := by norm_cast

end DirichletWeylBound.WeightedAFEDiagonalBound
