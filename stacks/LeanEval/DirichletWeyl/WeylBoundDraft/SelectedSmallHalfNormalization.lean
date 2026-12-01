module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SelectedCoreLossBound

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.SelectedSmallHalfNormalization
open Real PhysicalProfileDyadic AdmissibleShortHGaussianNormalized SelectedCoreNormalizedMass SelectedCoreScaleBounds

/-- Exact half-contour normalization with the full tenth-order width cost. -/
lemma mass {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {T Δ σ : ℝ}
    (hT : 0<T) (hΔ : 0≤Δ) (hσ : σ^2=1) (v : DyadicTailSummation.Index)
    (e : HOctantPoisson.Signs) (k : Index 4) (a : ℝ)
    (ha : ∀i,0<stationary σ v.2 e (scales k) i) :
    Δ^22*(∏i,scales k i^(1/2+a))*‖AdmissibleShortRetainedHProfile.amplitude χ T Δ v (scales k)‖*
      (center q v.2 (scales k))^(-3/2:ℝ)/T*(q:ℝ)^(3/2+a)=
      ‖AdmissibleShortHFullFamily.coefficient q v‖*Δ^23/Real.pi*
        Real.sqrt (parameterProduct σ v e k)*((∏i,scales k i)*(q:ℝ))^a := by
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have hP : 0<(∏i,scales k i) := Finset.prod_pos (fun i _=>scales_pos k i)
  rw [SelectedCoreHalfCancellation.product_shift (scales k) (scales_pos k),Real.rpow_add hq,
    Real.mul_rpow hP.le hq.le]
  calc
    _ = (‖AdmissibleShortRetainedHProfile.amplitude χ T Δ v (scales k)‖*Δ^9*
      (center q v.2 (scales k))^(-3/2:ℝ)/T*Real.sqrt (∏i,scales k i)*(q:ℝ)^(3/2:ℝ))*
        (Δ^13*(∏i,scales k i)^a*(q:ℝ)^a) := by ring
    _ = _ := by rw [SelectedCoreNormalizedMass.half_mass χ hT hΔ hσ v e k ha];ring

/-- Coarse good(Q) suffices for the remaining small powers after exact half-contour cancellation. -/
theorem exists_bound (a : ℝ) (ha : 0≤a) :
    ∃C : ℝ,0<C ∧ ∀(q : ℕ)[NeZero q] (χ : DirichletCharacter ℂ q)
      (T Δ σ : ℝ)(K : ℕ)(v : DyadicTailSummation.Index)(e : HOctantPoisson.Signs)(k : Index 4),
      64*Real.pi≤T → 0≤Δ → σ^2=1 → v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T) →
      k∈AdmissibleShortRetainedHSelection.selected q T K v e σ →
      Δ^22*(∏i,scales k i^(1/2+a))*‖AdmissibleShortRetainedHProfile.amplitude χ T Δ v (scales k)‖*
        (center q v.2 (scales k))^(-3/2:ℝ)/T*(q:ℝ)^(3/2+a)≤
      C*‖AdmissibleShortHFullFamily.coefficient q v‖*Δ^23*((q:ℝ)*T)^(21*a) := by
  have hconst : 0<constant := constant_pos
  refine ⟨Real.sqrt (constant^3)/Real.pi*(constant^4)^a,by positivity,?_⟩
  intro q _ χ T Δ σ K v e k hT hΔ hσ hv hk
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have hT1 : 1≤T := by nlinarith [Real.pi_gt_three]
  have hT0 : 0<T := by linarith
  have hQ : 0<(q:ℝ)*T := mul_pos hq hT0
  have hP : 0<(∏i,scales k i) := Finset.prod_pos (fun i _=>scales_pos k i)
  have hbase : (∏i,scales k i)*(q:ℝ)≤constant^4*((q:ℝ)*T)^21 := by
    calc
      _ ≤ (constant^4*((q:ℝ)*T)^20)*((q:ℝ)*T) := mul_le_mul
        (SelectedCoreLossBound.product_le hT hσ hv hk)
        (le_mul_of_one_le_right hq.le hT1) hq.le (by positivity)
      _ = _ := by ring
  have hp := Real.rpow_le_rpow (mul_pos hP hq).le hbase ha
  rw [Real.mul_rpow (by positivity : 0≤constant^4) (by positivity),←Real.rpow_natCast_mul hQ.le 21 a] at hp
  norm_num only [Nat.cast_ofNat] at hp
  rw [mass χ hT0 hΔ hσ v e k a (fun i=>(stationary_bounds hk i).1)]
  calc
    _ ≤ ‖AdmissibleShortHFullFamily.coefficient q v‖*Δ^23/Real.pi*
      Real.sqrt (constant^3)*((constant^4)^a*((q:ℝ)*T)^(21*a)) := by
        gcongr
        · exact SelectedCoreLossBound.parameterProduct_le hk
    _ = _ := by ring

end DirichletWeylBound.SelectedSmallHalfNormalization
