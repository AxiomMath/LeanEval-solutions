module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SelectedCoreLossBound

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.SelectedLeftPrincipalLoss
open Real PhysicalProfileDyadic AdmissibleShortHGaussianNormalized

/-- The actual left-line principal q^(1/2) factor gives a full additional 1/q saving
relative to the already normalized nonprincipal scalar. -/
theorem exists_bound (η : ℝ) (hη : 0≤η) :
    ∃C : ℝ,0<C ∧ ∀(q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (T Δ σ : ℝ) (K : ℕ) (v : DyadicTailSummation.Index) (e : HOctantPoisson.Signs) (k : Index 4),
      64*Real.pi≤T → 0≤Δ → σ^2=1 → v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T) →
      k∈AdmissibleShortRetainedHSelection.selected q T K v e σ →
      ‖AdmissibleShortRetainedHProfile.amplitude χ T Δ v (scales k)‖*Δ^9*
        (center q v.2 (scales k))^(-3/2:ℝ)/T*(∏i,scales k i^(1/2+η))*
        (q:ℝ)^(1/2:ℝ)*(T^2/center q v.2 (scales k))^(1+η)≤
      C*‖AdmissibleShortHFullFamily.coefficient q v‖*Δ^10*T*((q:ℝ)*T)^(21*η)/(q:ℝ) := by
  obtain ⟨C,hC,hb⟩ := SelectedCoreLossBound.exists_bound η hη
  refine ⟨C,hC,?_⟩
  intro q _ χ T Δ σ K v e k hT hΔ hσ hv hk
  have hq1 : (1:ℝ)≤q := by exact_mod_cast NeZero.one_le
  have hq0 : (0:ℝ)<q := lt_of_lt_of_le zero_lt_one hq1
  have hT0 : 0<T := lt_of_lt_of_le (by positivity) hT
  have hX := center_pos q v.2 _ (scales_pos k)
  have hqp : (q:ℝ)^(1/2:ℝ)*(q:ℝ)≤(q:ℝ)^(3/2+η) := by
    calc
      _ = (q:ℝ)^(1/2:ℝ)*(q:ℝ)^(1:ℝ) := by rw [Real.rpow_one]
      _ = (q:ℝ)^(3/2:ℝ) := by rw [←Real.rpow_add hq0];norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
  have hP : 0≤∏i,scales k i^(1/2+η) := Finset.prod_nonneg (fun i _=>Real.rpow_nonneg (scales_pos k i).le _)
  have hs := hb q χ T Δ σ K v e k hT hΔ hσ hv hk
  apply (le_div_iff₀ hq0).mpr
  apply le_trans ?_ hs
  calc
    _ = (‖AdmissibleShortRetainedHProfile.amplitude χ T Δ v (scales k)‖*Δ^9*
      (center q v.2 (scales k))^(-3/2:ℝ)/T*(∏i,scales k i^(1/2+η))*
      (T^2/center q v.2 (scales k))^(1+η))*((q:ℝ)^(1/2:ℝ)*(q:ℝ)) := by ring
    _ ≤ (‖AdmissibleShortRetainedHProfile.amplitude χ T Δ v (scales k)‖*Δ^9*
      (center q v.2 (scales k))^(-3/2:ℝ)/T*(∏i,scales k i^(1/2+η))*
      (T^2/center q v.2 (scales k))^(1+η))*(q:ℝ)^(3/2+η) :=
      mul_le_mul_of_nonneg_left hqp (by positivity)
    _ = _ := by ring

end DirichletWeylBound.SelectedLeftPrincipalLoss
