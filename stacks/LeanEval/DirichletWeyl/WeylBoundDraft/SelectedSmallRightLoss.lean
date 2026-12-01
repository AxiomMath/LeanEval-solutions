module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SelectedSmallNarrowScale
public import LeanEval.DirichletWeyl.WeylBoundDraft.SelectedCoreLossBound

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.SelectedSmallRightLoss
open Real PhysicalProfileDyadic AdmissibleShortHGaussianNormalized SelectedCoreScaleBounds

/-- Exact original right-line normalization on true narrow AFE indices has only small contour,
narrow-range and physical transition losses; the original coefficient is retained. -/
theorem exists_bound (c : ℝ) (hc : 0≤c) :
    ∃C : ℝ,0<C ∧ ∀(q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (T Δ σ ρ θ : ℝ) (K : ℕ) (v : DyadicTailSummation.Index)
      (e : HOctantPoisson.Signs) (k : Index 4),
      64*Real.pi≤T → 0≤Δ → σ^2=1 →
      v∈AdmissibleShortZeroNarrow.indices ((q:ℝ)*T) ρ →
      k∈AdmissibleShortRetainedHSelection.selected q T K v e σ →
      T^2/center q v.2 (scales k)≤((q:ℝ)*T)^θ →
      Δ^20*(∏i,scales k i^(1+c))*‖AdmissibleShortRetainedHProfile.amplitude χ T Δ v (scales k)‖*
        (center q v.2 (scales k))^(-3/2:ℝ)/T≤
        C*‖AdmissibleShortHFullFamily.coefficient q v‖*Δ^21*T*((q:ℝ)*T)^(20*c+ρ+θ/2) := by
  classical
  have hconst : 0<constant := constant_pos
  refine ⟨constant^3/Real.pi*(constant^4)^c,by positivity,?_⟩
  intro q _ χ T Δ σ ρ θ K v e k hT hΔ hσ hv hk hU
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have hT1 : 1≤T := by nlinarith [Real.pi_gt_three]
  have hT0 : 0<T := by linarith
  have hQ : 0<(q:ℝ)*T := mul_pos hq hT0
  have hvgood := (Finset.mem_filter.mp hv).1
  have ha := fun i=>(stationary_bounds hk i).1
  have hap : 0≤SelectedCoreNormalizedMass.parameterProduct σ v e k := by
    unfold SelectedCoreNormalizedMass.parameterProduct
    exact mul_nonneg (mul_nonneg (ha 0).le (ha 1).le) (ha 2).le
  have hP0 : 0≤∏i,scales k i := Finset.prod_nonneg (fun i _=>(scales_pos k i).le)
  have hp := SelectedCoreLossBound.product_le hT hσ hvgood hk
  have hpow := Real.rpow_le_rpow (Finset.prod_nonneg (fun i _=>(scales_pos k i).le)) hp hc
  rw [Real.mul_rpow (by positivity) (by positivity),←Real.rpow_natCast_mul hQ.le 20 c] at hpow
  norm_num only [Nat.cast_ofNat] at hpow
  have hs := SelectedSmallNarrowScale.actual hT1 v k hv hU
  have haB := SelectedCoreLossBound.parameterProduct_le hk
  rw [SelectedSmallRightNormalization.right_mass χ hT0 hΔ hσ v e k c ha]
  calc
    _ = ‖AdmissibleShortHFullFamily.coefficient q v‖*Δ^21/Real.pi*
      SelectedCoreNormalizedMass.parameterProduct σ v e k*
      (Real.sqrt (TriplePhaseStationaryDyadic.heightScale v.2*scales k 3)/(q:ℝ)^(3/2:ℝ))*(∏i,scales k i)^c := by ring
    _ ≤ ‖AdmissibleShortHFullFamily.coefficient q v‖*Δ^21/Real.pi*constant^3*
      (T*((q:ℝ)*T)^(ρ+θ/2))*((constant^4)^c*((q:ℝ)*T)^(20*c)) := by
      gcongr
    _ = _ := by
      have he : ((q:ℝ)*T)^(ρ+θ/2)*((q:ℝ)*T)^(20*c)=((q:ℝ)*T)^(20*c+ρ+θ/2) := by
        rw [←Real.rpow_add hQ]
        congr 1
        ring
      rw [←he]
      ring

end DirichletWeylBound.SelectedSmallRightLoss
