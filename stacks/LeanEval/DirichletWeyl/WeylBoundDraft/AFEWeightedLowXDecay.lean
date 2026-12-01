module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AFEWeightedLowSeedExponential
public import LeanEval.DirichletWeyl.WeylBoundDraft.StripFourierQuantitative

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AFEWeightedLowXDecay
open Complex MeasureTheory Set AFEWeightedLowSchwartz AFEWeightedLowFourier
open scoped FourierTransform SchwartzMap

/-- The actual Mellin-Re2 estimate keeps its constant outside the positive AFE argument. -/
theorem weighted_bound {T : ℝ} (hT : 0<T) (j : ℕ) (hj : 1≤j) :
    ∃A : ℝ,0≤A ∧ ∀{q : ℕ}(χ : DirichletCharacter ℂ q)(x : ℝ),0<x →
      ∀z : ℂ,|z.im|≤11/8 → ‖weighted T χ j x z‖≤A*x^(-2:ℝ)/(1+|z.re|)^2 := by
  obtain ⟨B,hB,hb⟩ := LowTestWeightedStrip.weighted_bound hT
    (by norm_num : (0:ℝ)≤11/8) (by norm_num : (11:ℝ)/8<3/2) (2+2*j)
  obtain ⟨C,hC,hc⟩ := GL2ExtendedWeightBound.exists_scaledJet_bound j hj 0
  refine ⟨C*B,by positivity,?_⟩
  intro q χ x hx z hz
  have hs : z∈GL2ExtendedWeightBound.closedStrip := by change |z.im|≤3/2;linarith
  have hw := hc χ z hs x hx
  change ‖GL2ComplexWeight.weight χ j z x‖≤_ at hw
  apply (le_div_iff₀ (by positivity)).mpr
  rw [weighted,norm_mul]
  calc
    _ ≤ (‖LowTestSchwartzPacket.weighted T z‖*
      (C*(1+|z.re|)^(2*j)*x^(-2:ℝ)))*(1+|z.re|)^2 := by gcongr
    _ = (C*x^(-2:ℝ))*((1+|z.re|)^(2+2*j)*‖LowTestSchwartzPacket.weighted T z‖) := by
      rw [pow_add];ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (hb z hz) (by positivity)).trans_eq (by ring)

/-- Uniform-in-x Fourier decay obtained from the actual shifted Mellin-weighted spectral packet. -/
theorem inverse_bound (T : ℝ) (hT : 0<T) (j : ℕ) (hj : 1≤j) :
    ∃C : ℝ,0≤C ∧ ∀{q : ℕ}(χ : DirichletCharacter ℂ q)(x : ℝ)(hx : 0<x)(v : ℝ),
      ‖inverse T hT χ j hj x hx v‖≤C*x^(-2:ℝ)*Real.exp (-2*Real.pi*(11/8)*|v|) := by
  obtain ⟨A,hA,hb⟩ := weighted_bound hT j hj
  refine ⟨∫t : ℝ,A/(1+|t|)^2,integral_nonneg (fun t => by positivity),?_⟩
  intro q χ x hx v
  have h := StripFourierQuantitative.decay_bound (by norm_num : (0:ℝ)≤11/8)
    (differentiable_strip T χ j hj x hx) (hb χ x hx) v
  rw [inverse_coe T hT χ j hj x hx] at h
  have he : (∫t : ℝ,A*x^(-2:ℝ)/(1+|t|)^2)=(∫t : ℝ,A/(1+|t|)^2)*x^(-2:ℝ) := by
    simp_rw [mul_div_right_comm A]
    rw [integral_mul_const]
  simpa only [he] using h

/-- Both actual inverse-Fourier constants have uniform Mellin-Re2 decay. -/
theorem constants_bound (T : ℝ) (hT : 0<T) (j : ℕ) (hj : 1≤j) :
    ∃D : ℝ,0≤D ∧ ∀{q : ℕ}(χ : DirichletCharacter ℂ q)(x : ℝ)(hx : 0<x),
      AFEWeightedLowSeedExponential.smallConstant T hT χ j hj x hx≤D*x^(-2:ℝ) ∧
      AFEWeightedLowSeedExponential.boundedConstant T hT χ j hj x hx≤D*x^(-2:ℝ) := by
  obtain ⟨C,hC,hb⟩ := inverse_bound T hT j hj
  let a : ℝ := Real.pi/4
  have ha : 0<a := by dsimp [a];positivity
  let D : ℝ := (1/Real.pi)*C*(∫v : ℝ,Real.exp (-a*|v|))
  have hD : 0≤D := by dsimp [D];exact mul_nonneg (by positivity) (integral_nonneg fun _ => (Real.exp_pos _).le)
  refine ⟨D,hD,?_⟩
  intro q χ x hx
  have hp (v : ℝ) : (Real.cosh (2*Real.pi*v))^(5/4:ℝ)*‖inverse T hT χ j hj x hx v‖≤
      (C*x^(-2:ℝ))*Real.exp (-a*|v|) := by
    calc
      _ ≤ (Real.exp |2*Real.pi*v|)^(5/4:ℝ)*
          (C*x^(-2:ℝ)*Real.exp (-2*Real.pi*(11/8)*|v|)) := by
        apply mul_le_mul
        · exact Real.rpow_le_rpow (Real.cosh_pos _).le (cosh_le_exp _) (by norm_num)
        · exact hb χ x hx v
        · exact norm_nonneg _
        · positivity
      _ = _ := by
        rw [←Real.exp_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos Real.pi_pos,
          mul_left_comm,←Real.exp_add]
        dsimp [a]
        congr 2
        ring
  have hi := integral_mono (integrable_power T hT χ j hj x hx)
    ((ExponentialFourierMoment.integrable_exp_abs ha).const_mul (C*x^(-2:ℝ))) hp
  rw [integral_const_mul] at hi
  have hs : AFEWeightedLowSeedExponential.smallConstant T hT χ j hj x hx≤D*x^(-2:ℝ) := by
    exact (mul_le_mul_of_nonneg_left hi (by positivity : (0:ℝ)≤1/Real.pi)).trans_eq (by dsimp [D];ring)
  refine ⟨hs,le_trans ?_ hs⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity : (0:ℝ)≤1/Real.pi)
  apply integral_mono (inverse T hT χ j hj x hx).integrable.norm (integrable_power T hT χ j hj x hx)
  intro v
  exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_rpow (Real.one_le_cosh _) (by norm_num))

end DirichletWeylBound.AFEWeightedLowXDecay
