module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AFEWeightedLowXDecay
public import LeanEval.DirichletWeyl.WeylBoundDraft.LogProfileQuantitative
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalNoncompactPoincare

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AFEWeightedLowQuantitative
open Complex MeasureTheory Set AFEWeightedLowSeedExponential

/-- Both ends of the actual spatial logarithmic profile have a uniform x^-2 coefficient. -/
theorem ends (T : ℝ) (hT : 0<T) (j : ℕ) (hj : 1≤j) :
    ∃K : ℝ,0≤K ∧ ∀{q : ℕ}(χ : DirichletCharacter ℂ q)(x : ℝ)(hx : 0<x),
      (∀r,‖OriginalKLAFEWeightedLow.profile T hT χ j hj x hx r‖≤K*x^(-2:ℝ)*Real.exp ((5/4)*r)) ∧
      (∀r,‖OriginalKLAFEWeightedLow.profile T hT χ j hj x hx r‖≤K*x^(-2:ℝ)*Real.exp (-(2*Real.pi*Real.exp r))) := by
  obtain ⟨D,hD,hb⟩ := AFEWeightedLowXDecay.constants_bound T hT j hj
  let P : ℝ := (2*Real.pi)^(5/4:ℝ)
  have hP : 0≤P := by dsimp [P];positivity
  refine ⟨D*(P+1),by positivity,?_⟩
  intro q χ x hx
  have hp := (hb χ x hx).1
  have hq := (hb χ x hx).2
  constructor
  · intro r
    apply (profile_small T hT χ j hj x hx r).trans
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    calc
      _ ≤ (D*x^(-2:ℝ))*P := mul_le_mul_of_nonneg_right hp hP
      _ ≤ _ := by nlinarith [mul_nonneg hD (Real.rpow_nonneg hx.le (-2))]
  · intro r
    rw [profile_eq_synthesis]
    apply (synthesis_exp_bound T hT χ j hj x hx (u:=2*Real.pi*Real.exp r) (by positivity)).trans
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    exact hq.trans (by nlinarith [mul_nonneg (mul_nonneg hD hP) (Real.rpow_nonneg hx.le (-2))])

/-- Genuine spatial envelope, exponential moment, and vertical energy with uniform AFE argument decay. -/
theorem bounds (T : ℝ) (hT : 0<T) (j : ℕ) (hj : 1≤j) :
    ∃A M E : ℝ,0≤A ∧ 0≤M ∧ 0≤E ∧ ∀{q : ℕ}(χ : DirichletCharacter ℂ q)(x : ℝ)(hx : 0<x),
      (∀r,‖OriginalKLAFEWeightedLow.profile T hT χ j hj x hx r‖≤A*x^(-2:ℝ)*Real.exp r) ∧
      (∫r : ℝ,Real.exp (-r)*‖OriginalKLAFEWeightedLow.profile T hT χ j hj x hx r‖)≤M*x^(-2:ℝ) ∧
      HyperbolicSeedDiagonal.mass (OriginalKLAFEWeightedLow.seed T χ j x)≤E*x^(-4:ℝ) := by
  obtain ⟨K,hK,hb⟩ := ends T hT j hj
  let M0 : ℝ := ∫r : ℝ,Real.exp (-(1/4)*|r|)
  let E0 : ℝ := ∫r : ℝ,Real.exp (-2*|r|)
  have hM : 0≤M0 := integral_nonneg fun _ => (Real.exp_pos _).le
  have hE : 0≤E0 := integral_nonneg fun _ => (Real.exp_pos _).le
  refine ⟨2*K,(2*K)*M0,(2*K)^2*E0,by positivity,by positivity,by positivity,?_⟩
  intro q χ x hx
  have hKx : 0≤K*x^(-2:ℝ) := by positivity
  have hs := (hb χ x hx).1
  have hl := (hb χ x hx).2
  have hm := integrable_moment T hT χ j hj x hx
  have hi : Integrable (fun r => ‖OriginalKLAFEWeightedLow.profile T hT χ j hj x hx r‖^2) :=
    (memLp_two_iff_integrable_sq_norm (OriginalKLAFEWeightedLow.profile T hT χ j hj x hx).continuous.aestronglyMeasurable).mp
      ((OriginalKLAFEWeightedLow.profile T hT χ j hj x hx).memLp 2)
  constructor
  · intro r
    simpa only [←add_mul,←two_mul,mul_assoc] using LogExponentialMoment.global_bound hKx hKx hs
      (LogProfileQuantitative.bounded hKx hl) r
  constructor
  · exact (LogProfileQuantitative.moment_bound hKx hKx hs hl hm).trans_eq (by dsimp [M0];ring)
  · rw [OriginalKLAFEWeightedLow.seed_eq T hT χ j hj x hx,LogProfileQuantitative.mass_eq_log]
    apply (LogProfileQuantitative.energy_bound hKx hKx hs hl hi).trans_eq
    have hp : (x^(-2:ℝ))^2=x^(-4:ℝ) := by rw [←Real.rpow_natCast,←Real.rpow_mul hx.le];norm_num
    calc
      _ = (2*K)^2*E0*(x^(-2:ℝ))^2 := by dsimp [E0];ring
      _ = _ := by rw [hp]

end DirichletWeylBound.AFEWeightedLowQuantitative
