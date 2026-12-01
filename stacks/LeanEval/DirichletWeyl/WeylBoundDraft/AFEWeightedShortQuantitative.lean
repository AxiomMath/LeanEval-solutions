module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AFEWeightedShortXDecay
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalWeightedShortAFEVector

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AFEWeightedShortQuantitative
open Complex MeasureTheory Set PositiveWeightedL2Core KLHilbertMeasures

/-- True original vertical energy is the actual spectral L2 mass. -/
lemma energy_eq (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1≤j) (x : ℝ) (hx : 0<x) :
    HyperbolicSeedDiagonal.mass (OriginalKLAFEWeightedShort.seed T Δ χ j x)=
      ∫t : Positive,‖AFEWeightedShortPacket.packet T Δ χ j x t‖^2 ∂spectral := by
  rw [←AFEWeightedShortSynthesis.norm_identity T Δ hΔ hT χ j hj x hx,
    integral_spatial (fun u : ℝ => ‖AFEWeightedShortSynthesis.seed T Δ χ j x u‖^2)]
  unfold HyperbolicSeedDiagonal.mass OriginalKLAFEWeightedShort.seed
  rw [PoincareKLSeed.energy_eq (by positivity : 0<2*Real.pi)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  simp only [spatialWeight,smul_eq_mul,div_eq_mul_inv,mul_comm,mul_one]

/-- Re2 decay yields uniform x^-4 energy of the actual seed, without a spatial energy assumption. -/
lemma energy_bound (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) (j : ℕ) (hj : 1≤j) :
    ∃E : ℝ,0≤E ∧ ∀{q : ℕ}(χ : DirichletCharacter ℂ q)(x : ℝ),0<x →
      HyperbolicSeedDiagonal.mass (OriginalKLAFEWeightedShort.seed T Δ χ j x)≤E*x^(-4:ℝ) := by
  obtain ⟨A,hA,hw⟩ := GL2ExtendedWeightBound.exists_scaledJet_bound j hj 0
  let f : Positive→ℝ := fun t => (1+|(t:ℝ)|)^(2*j)*‖AdmissibleShortRoot.root T Δ (t:ℂ)‖
  have hm := AdmissibleShortSmooth.memLp_polynomial hΔ hT (2*j)
  have hi : Integrable (fun t => (f t)^2) spectral := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mp hm
  let J : ℝ := ∫t : Positive,(f t)^2 ∂spectral
  have hJ : 0≤J := integral_nonneg (fun _ => sq_nonneg _)
  refine ⟨A^2*J,by positivity,?_⟩
  intro q χ x hx
  have hpacket := AFEWeightedShortPacket.memLp hΔ hT χ j hj hx
  have hpi := (memLp_two_iff_integrable_sq_norm hpacket.aestronglyMeasurable).mp hpacket
  rw [energy_eq T Δ hΔ hT χ j hj x hx]
  calc
    _ ≤ ∫t : Positive,(A*x^(-2:ℝ))^2*(f t)^2 ∂spectral := by
      apply integral_mono hpi (hi.const_mul _)
      intro t
      have h := hw χ (t:ℂ) (by change |(t:ℂ).im|≤3/2;norm_num) x hx
      change ‖GL2ComplexWeight.weight χ j (t:ℂ) x‖≤_ at h
      rw [GL2ComplexWeight.weight_real] at h
      have hp : ‖AFEWeightedShortPacket.packet T Δ χ j x t‖≤(A*x^(-2:ℝ))*f t := by
        rw [AFEWeightedShortPacket.packet,norm_mul]
        exact (mul_le_mul_of_nonneg_left (by simpa only [ofReal_re] using h) (norm_nonneg _)).trans_eq (by dsimp [f];ring)
      exact (pow_le_pow_left₀ (norm_nonneg _) hp 2).trans_eq (mul_pow _ _ _)
    _ = (A*x^(-2:ℝ))^2*J := integral_const_mul _ _
    _ = _ := by
      have hp : (x^(-2:ℝ))^2=x^(-4:ℝ) := by rw [←Real.rpow_natCast,←Real.rpow_mul hx.le];norm_num
      rw [mul_pow,hp];ring

/-- Uniform envelope and logarithmic moment of the actual NEWshort weighted profile. -/
lemma profile_bounds (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) (j : ℕ) (hj : 1≤j) :
    ∃A M : ℝ,0≤A ∧ 0≤M ∧ ∀{q : ℕ}(χ : DirichletCharacter ℂ q)(x : ℝ)(hx : 0<x),
      (∀r : ℝ,‖OriginalWeightedShortAFEVector.profile T Δ hΔ hT χ j hj x hx r‖≤A*x^(-2:ℝ)*Real.exp r) ∧
      (∫r : ℝ,Real.exp (-r)*‖OriginalWeightedShortAFEVector.profile T Δ hΔ hT χ j hj x hx r‖)≤M*x^(-2:ℝ) := by
  obtain ⟨C,hC,hb⟩ := AFEWeightedShortXDecay.global_bounds T Δ hΔ hT j hj
  let D : ℝ := C*(2*Real.pi)^(5/4:ℝ)+C
  have hD : 0≤D := by dsimp [D];positivity
  let J : ℝ := ∫r : ℝ,Real.exp (-(1/4)*|r|)
  have hJ : 0≤J := integral_nonneg (fun _ => (Real.exp_pos _).le)
  refine ⟨D,D*J,hD,by positivity,?_⟩
  intro q χ x hx
  have h := hb χ x hx
  have hs := PositiveAxisLogMoment.profile_bounds (by positivity : 0<2*Real.pi) h.1 h.2
  let F := OriginalWeightedShortAFEVector.profile T Δ hΔ hT χ j hj x hx
  have he (r : ℝ) : F r=AFEWeightedShortSynthesis.seed T Δ χ j x ((2*Real.pi)*Real.exp r) :=
    AFEWeightedShortSchwartz.scaledProfile_apply χ j hj x hx (by positivity) hΔ hT r
  have hsmall (r : ℝ) : ‖F r‖≤(C*(2*Real.pi)^(5/4:ℝ))*x^(-2:ℝ)*Real.exp ((5/4)*r) := by
    rw [he];exact (hs.1 r).trans_eq (by ring)
  have hlarge (r : ℝ) : ‖F r‖≤C*x^(-2:ℝ) := by rw [he];exact hs.2 r
  have hm (r : ℝ) : Real.exp (-r)*‖F r‖≤D*x^(-2:ℝ)*Real.exp (-(1/4)*|r|) := by
    by_cases hr : 0≤r
    · rw [abs_of_nonneg hr]
      calc
        _ ≤ C*x^(-2:ℝ)*Real.exp (-r) := by nlinarith [mul_le_mul_of_nonneg_left (hlarge r) (Real.exp_pos (-r)).le]
        _ ≤ D*x^(-2:ℝ)*Real.exp (-(1/4)*r) := by
          apply mul_le_mul _ (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by positivity)
          dsimp [D]
          nlinarith [mul_nonneg (by positivity : 0≤C*(2*Real.pi)^(5/4:ℝ)) (Real.rpow_nonneg hx.le (-2))]
    · rw [abs_of_neg (lt_of_not_ge hr)]
      calc
        _ ≤ Real.exp (-r)*((C*(2*Real.pi)^(5/4:ℝ))*x^(-2:ℝ)*Real.exp ((5/4)*r)) :=
          mul_le_mul_of_nonneg_left (hsmall r) (Real.exp_pos _).le
        _ = (C*(2*Real.pi)^(5/4:ℝ))*x^(-2:ℝ)*Real.exp (-(1/4)*(-r)) := by
          rw [mul_left_comm,←Real.exp_add];congr 2;ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          dsimp [D];nlinarith [mul_nonneg hC.le (Real.rpow_nonneg hx.le (-2))]
  constructor
  · intro r
    have henv := LogExponentialMoment.global_bound (by positivity) (by positivity) hsmall hlarge r
    exact henv.trans_eq (by dsimp [D];ring)
  · calc
      _ ≤ ∫r : ℝ,D*x^(-2:ℝ)*Real.exp (-(1/4)*|r|) :=
        integral_mono (OriginalWeightedShortAFEVector.moment T Δ hΔ hT χ j hj x hx)
          ((ExponentialFourierMoment.integrable_exp_abs (by norm_num : (0:ℝ)<1/4)).const_mul _) hm
      _ = _ := by rw [integral_const_mul];dsimp [J];ring

/-- Actual NEWshort bounds with constants preceding every modulus, character and positive AFE argument. -/
theorem bounds (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) (j : ℕ) (hj : 1≤j) :
    ∃A M E : ℝ,0≤A ∧ 0≤M ∧ 0≤E ∧ ∀{q : ℕ}(χ : DirichletCharacter ℂ q)(x : ℝ)(hx : 0<x),
      (∀r : ℝ,‖OriginalWeightedShortAFEVector.profile T Δ hΔ hT χ j hj x hx r‖≤A*x^(-2:ℝ)*Real.exp r) ∧
      (∫r : ℝ,Real.exp (-r)*‖OriginalWeightedShortAFEVector.profile T Δ hΔ hT χ j hj x hx r‖)≤M*x^(-2:ℝ) ∧
      HyperbolicSeedDiagonal.mass (OriginalKLAFEWeightedShort.seed T Δ χ j x)≤E*x^(-4:ℝ) := by
  obtain ⟨A,M,hA,hM,hp⟩ := profile_bounds T Δ hΔ hT j hj
  obtain ⟨E,hE,he⟩ := energy_bound T Δ hΔ hT j hj
  exact ⟨A,M,E,hA,hM,hE,fun χ x hx => ⟨(hp χ x hx).1,(hp χ x hx).2,he χ x hx⟩⟩

end DirichletWeylBound.AFEWeightedShortQuantitative
