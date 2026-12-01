module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TriplePhaseLogScaleJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.TriplePhaseStationaryNormalization

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex MeasureTheory Set Filter
open scoped Topology ContDiff FourierTransform
namespace DirichletWeylBound.TriplePhaseGaussianLogJets
open TriplePhaseStationaryGaussian TriplePhaseStationaryMap TriplePhaseStationaryQuadratic
open TriplePhaseQuadraticJets TriplePhaseLogScaleJets TriplePhaseStationaryNormalization

/-- The actual spatial Gaussian integral at logarithmic scale, before applying stationary phase. -/
def spatial (s : ℝ) (H : SchwartzMap Vector ℂ) (u : ℝ) : ℂ :=
  ∫ v : Vector, H v * Complex.exp (I*((2*Real.pi*Real.exp u*quadratic s v : ℝ) : ℂ))

def orientation (s : ℝ) : ℂ := Complex.exp (-I*s*Real.pi/4)

lemma norm_orientation (s : ℝ) : ‖orientation s‖ = 1 := by
  have he : -I*(s : ℂ)*Real.pi/4 = I*((-s*Real.pi/4 : ℝ) : ℂ) := by push_cast; ring
  rw [orientation, he, Complex.norm_exp_I_mul_ofReal]

/-- Exact Gaussian Fourier identity in logarithmic coordinates. -/
theorem spatial_eq {s : ℝ} (hs : s^2=1) (H : SchwartzMap Vector ℂ) (u : ℝ) :
    spatial s H u = (((2 : ℝ)^(-3/2 : ℝ) : ℝ) : ℂ) * orientation s *
      (Real.exp ((-3/2 : ℝ)*u) • profile s H ((-Real.pi/2)*Real.exp (-u))) := by
  have hid := stationary_identity H hs (show 0 < 4*Real.pi*Real.exp u by positivity)
  have hphase (v : Vector) :
      (4*Real.pi*Real.exp u)*quadratic s v/2 = 2*Real.pi*Real.exp u*quadratic s v := by ring
  have hrec : -2*Real.pi^2/(4*Real.pi*Real.exp u) = (-Real.pi/2)*Real.exp (-u) := by
    rw [Real.exp_neg]
    field_simp [Real.pi_ne_zero, Real.exp_ne_zero]
    ring
  have hc : (Real.sqrt (2*Real.pi/(4*Real.pi*Real.exp u)) : ℂ)^3 =
      (((2 : ℝ)^(-3/2 : ℝ) * Real.exp ((-3/2 : ℝ)*u) : ℝ) : ℂ) := by
    have he := gaussian_coefficient (Real.exp_pos u)
    rw [Real.mul_rpow (by norm_num) (Real.exp_pos u).le, ← Real.exp_mul] at he
    rw [mul_comm u (-3/2 : ℝ)] at he
    exact_mod_cast he
  simp_rw [hphase, hrec] at hid
  rw [hc] at hid
  change spatial s H u = _ at hid
  rw [hid]
  simp only [Complex.ofReal_mul, real_smul, orientation, profile, kernel]
  ring

lemma contDiff_spatial {s : ℝ} (hs : s^2=1) (H : SchwartzMap Vector ℂ) :
    ContDiff ℝ ∞ (spatial s H) := by
  have he : spatial s H = fun u : ℝ => (((2 : ℝ)^(-3/2 : ℝ) : ℝ) : ℂ) * orientation s *
      (Real.exp ((-3/2 : ℝ)*u) • profile s H ((-Real.pi/2)*Real.exp (-u))) := funext (spatial_eq hs H)
  rw [he]
  exact contDiff_const.mul ((by fun_prop : ContDiff ℝ ∞ (fun u : ℝ => Real.exp ((-3/2 : ℝ)*u))).smul
    ((contDiff_profile hs H).comp (by fun_prop)))

/-- Every actual logarithmic spatial Gaussian jet preserves the sharp dimension-three decay. -/
theorem norm_spatial_jet {s : ℝ} (hs : s^2=1) (H : SchwartzMap Vector ℂ)
    (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    ‖iteratedFDeriv ℝ n (spatial s H) u‖ ≤
      (2 : ℝ)^(-3/2 : ℝ) * coefficient n (-Real.pi/2) (-3/2) *
        momentSum H n * Real.exp ((-3/2 : ℝ)*u) := by
  have he : spatial s H = fun u : ℝ => (((2 : ℝ)^(-3/2 : ℝ) : ℝ) : ℂ) * orientation s *
      (Real.exp ((-3/2 : ℝ)*u) • profile s H ((-Real.pi/2)*Real.exp (-u))) := funext (spatial_eq hs H)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, he, iteratedDeriv_const_mul_field,
    norm_mul, norm_mul, norm_orientation, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos (by norm_num) _), ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  calc
    _ ≤ (2 : ℝ)^(-3/2 : ℝ) *
        (coefficient n (-Real.pi/2) (-3/2) * momentSum H n * Real.exp ((-3/2 : ℝ)*u)) :=
      mul_le_mul_of_nonneg_left (norm_weighted_jet hs H (-Real.pi/2) (-3/2) n hu)
        (Real.rpow_nonneg (by norm_num) _)
    _ = _ := by ring

/-- The same bound at a physical stationary scale X≥1, with literal X^(-3/2). -/
theorem norm_spatial_jet_at_log {s : ℝ} (hs : s^2=1) (H : SchwartzMap Vector ℂ)
    (n : ℕ) {X : ℝ} (hX : 1 ≤ X) :
    ‖iteratedFDeriv ℝ n (spatial s H) (Real.log X)‖ ≤
      (2 : ℝ)^(-3/2 : ℝ) * coefficient n (-Real.pi/2) (-3/2) * momentSum H n * X^(-3/2 : ℝ) := by
  have h := norm_spatial_jet hs H n (Real.log_nonneg hX)
  rw [mul_comm (-3/2 : ℝ) (Real.log X), ← Real.rpow_def_of_pos (by linarith : 0 < X)] at h
  exact h

/-- The sharp Gaussian logarithmic jet estimate from a finite set of genuine spatial derivative masses. -/
theorem exists_spatial_jet_bound (n : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (s : ℝ), s^2=1 → ∀ (H : SchwartzMap Vector ℂ) (B : ℝ), 0 ≤ B →
      (∀ i ≤ 2*n+4, TriplePhaseStationaryMoment.derivativeMass H i ≤ B) →
      ∀ X : ℝ, 1 ≤ X → ‖iteratedFDeriv ℝ n (spatial s H) (Real.log X)‖ ≤ C*B*X^(-3/2 : ℝ) := by
  obtain ⟨D,hD,hb⟩ := exists_momentSum_bound n
  let A : ℝ := (2 : ℝ)^(-3/2 : ℝ) * coefficient n (-Real.pi/2) (-3/2)
  have hA : 0 ≤ A := mul_nonneg (Real.rpow_nonneg (by norm_num) _) (coefficient_nonneg _ _ _)
  refine ⟨A*D+1, by positivity, ?_⟩
  intro s hs H B hB hmass X hX
  apply (norm_spatial_jet_at_log hs H n hX).trans
  calc
    _ ≤ A*(D*B)*X^(-3/2 : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by linarith) _)
      exact mul_le_mul_of_nonneg_left (hb H B hB hmass) hA
    _ ≤ (A*D+1)*B*X^(-3/2 : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by linarith) _)
      nlinarith

end DirichletWeylBound.TriplePhaseGaussianLogJets
