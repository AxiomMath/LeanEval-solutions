module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ZeroLatticeDecay
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllMinusFourier

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Real
open scoped FourierTransform
namespace DirichletWeylBound.MinusLatticeDecay
open DyadicPoisson NormalizedMinusEstimate TriplePhaseStationaryDyadic OffstationaryLattice

lemma envelope {q L T c : ℝ} (hq : 1≤q) (hL : 0≤L)
    (hT : 1≤T) (hTq : T≤q) (hc : 1≤c)
    (n : DyadicSeries.Scale) (hscale : ∀i,scales n i≤q^L) :
    heightScale n*AllMinusFourier.amplitude (1/4) 1 T (argumentScale n c)≤q^(6*L+3) := by
  have hq0 : 0<q := by positivity
  have hc0 : 0<c := by positivity
  have hT0 : 0<T := by positivity
  have hH := heightScale_pos n
  have hHq := ZeroPlusLargeRange.height_power hq n hscale
  have hX : 0<argumentScale n c := div_pos hH hc0
  unfold AllMinusFourier.amplitude
  split_ifs
  · norm_num only
    rw [← mul_assoc]
    exact (PlusFrequencyPowers.envelope hq hL hH.le hHq hT hTq hX.le
      (div_le_self hH.le hc)).trans (Real.rpow_le_rpow_of_exponent_le hq (by linarith))
  · have hdec : (1+argumentScale n c/T)^(-(1:ℝ))≤1 := by
      rw [Real.rpow_neg_one]
      exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))
    calc
      _ ≤ heightScale n*T^3 := by nlinarith only [mul_le_mul_of_nonneg_left hdec (by positivity : 0≤heightScale n*T^3)]
      _ ≤ q^(3*L)*q^3 := by gcongr
      _ = q^(3*L+3) := by rw [Real.rpow_add hq0,Real.rpow_ofNat]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hq (by linarith)

lemma derivative_scale {q L T c : ℝ} (hq : 1≤q) (hL : 0≤L)
    (hT : 1≤T) (hTq : T≤q) (hc : 1≤c) (hcq : c≤q^L)
    (n : DyadicSeries.Scale) (hscale : ∀i,scales n i≤q^L) :
    1≤c*AllMinusFourier.frequencyScale T (argumentScale n c) ∧
      c*AllMinusFourier.frequencyScale T (argumentScale n c)≤2*q^(4*L+1) := by
  have hc0 : 0<c := by positivity
  have hq0 : 0<q := by positivity
  have hH := heightScale_pos n
  have hX : 0<argumentScale n c := div_pos hH hc0
  unfold AllMinusFourier.frequencyScale
  split_ifs
  · exact ZeroLatticeDecay.derivative_scale hq hL hT hTq hc hcq n hscale
  · constructor
    · nlinarith only [mul_nonneg hc0.le (mul_nonneg hX.le (by positivity : 0≤T)),hc]
    · have hHq := ZeroPlusLargeRange.height_power hq n hscale
      calc
        _ = c+heightScale n*T := by unfold argumentScale heightScale;field_simp
        _ ≤ q^L+q^(3*L)*q := by gcongr
        _ = q^L+q^(3*L+1) := by rw [Real.rpow_add hq0,Real.rpow_one]
        _ ≤ q^(4*L+1)+q^(4*L+1) := add_le_add
          (Real.rpow_le_rpow_of_exponent_le hq (by linarith))
          (Real.rpow_le_rpow_of_exponent_le hq (by linarith))
        _ = _ := by ring

/-- All argument scales and all integer frequencies, uniformly in positive d. -/
theorem exists_squared_weight {L : ℝ} (hL : 0≤L) : ∃D : ℝ,0<D ∧
    ∀(q : ℕ) [NeZero q],∀χ : DirichletCharacter ℂ q,∀T d c : ℝ,
      1≤T → T≤q → 0<d → 1≤c → c≤(q:ℝ)^L → ∀n : DyadicSeries.Scale,
      (∀i,scales n i≤(q:ℝ)^L) → ∀m : Fin 3 → ℤ,
      ‖𝓕 (NormalizedDyadicWeight.minus χ T d c n) (MultidimensionalPoisson.latticePoint 3 c⁻¹ m)‖≤
        D*(q:ℝ)^(54*L+15)*(weight m)^2 := by
  obtain ⟨D,hD,hDb⟩ := AllMinusFourier.exists_normalized_minus_product_bound
    (δ := 1/4) (by norm_num) (by norm_num) 1 4 (by norm_num) (by norm_num)
  refine ⟨4096*D,by positivity,?_⟩
  intro q _ χ T d c hT hTq hd hc hcq n hscale m
  have hq1 : (1:ℝ)≤q := by exact_mod_cast NeZero.pos q
  have hq0 : (0:ℝ)<q := by positivity
  have hc0 : 0<c := by positivity
  have hX : 0<argumentScale n c := div_pos (heightScale_pos n) hc0
  have hP := AllMinusFourier.frequencyScale_pos hT hX
  have he := envelope hq1 hL hT hTq hc n hscale
  have hU := derivative_scale hq1 hL hT hTq hc hcq n hscale
  have hw := ZeroLatticeDecay.product_decay hU.1 (scales n) (SupportedZeroModulus.scales_one_le n) m
  have hb := hDb q χ T d c n hT hd hc0 (MultidimensionalPoisson.latticePoint 3 c⁻¹ m)
  have hp : (∏i : Fin 3,(1+scales n i*|(MultidimensionalPoisson.latticePoint 3 c⁻¹ m) i|/
      AllMinusFourier.frequencyScale T (argumentScale n c))^(-(4:ℝ))) =
      ∏i : Fin 3,(1+scales n i/(c*AllMinusFourier.frequencyScale T (argumentScale n c))*|(m i:ℝ)|)^(-(4:ℝ)) := by
    apply Finset.prod_congr rfl
    intro i _
    rw [MultidimensionalPoisson.latticePoint_apply,abs_mul,abs_inv,abs_of_pos hc0]
    congr 2
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [hp] at hb
  have ha := AllMinusFourier.amplitude_nonneg (1/4) 1 T hX hT
  calc
    _ ≤ D*(heightScale n*AllMinusFourier.amplitude (1/4) 1 T (argumentScale n c))*
        (c*AllMinusFourier.frequencyScale T (argumentScale n c))^12*(weight m)^2 := by
      apply hb.trans
      exact (mul_le_mul_of_nonneg_left hw (by positivity)).trans_eq (by dsimp [heightScale];ring)
    _ ≤ D*(q:ℝ)^(6*L+3)*(2*(q:ℝ)^(4*L+1))^12*(weight m)^2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact mul_le_mul (mul_le_mul_of_nonneg_left he hD.le)
        (pow_le_pow_left₀ (by positivity) hU.2 12) (by positivity) (by positivity)
    _ = _ := by
      rw [mul_pow,← Real.rpow_mul_natCast hq0.le]
      norm_num only [Nat.cast_ofNat]
      calc
        _ = 4096*D*((q:ℝ)^(6*L+3)*(q:ℝ)^((4*L+1)*12))*(weight m)^2 := by ring
        _ = _ := by rw [← Real.rpow_add hq0];congr 3;ring

end DirichletWeylBound.MinusLatticeDecay
