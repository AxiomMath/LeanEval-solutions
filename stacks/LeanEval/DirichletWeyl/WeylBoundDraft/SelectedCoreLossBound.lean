module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SelectedCoreNormalizedMass

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.SelectedCoreLossBound
open Real PhysicalProfileDyadic AdmissibleShortHGaussianNormalized SelectedCoreScaleBounds

lemma u_le {q K : ℕ} {T σ : ℝ} {v : DyadicTailSummation.Index}
    {e : HOctantPoisson.Signs} {k : Index 4} (hT : 0<T)
    (hX : 0<center q v.2 (scales k))
    (hk : k∈AdmissibleShortRetainedHSelection.selected q T K v e σ) :
    T^2/center q v.2 (scales k)≤32*Real.pi*T := by
  have h := AdmissibleShortRetainedHGeometry.center_lower hk
  have hh : T≤(32*Real.pi)*center q v.2 (scales k) := by
    have hh := (div_le_iff₀ (by positivity : 0<32*Real.pi)).mp h
    nlinarith
  apply (div_le_iff₀ hX).mpr
  nlinarith [mul_le_mul_of_nonneg_left hh hT.le]

lemma parameterProduct_le {q K : ℕ} {T σ : ℝ} {v : DyadicTailSummation.Index}
    {e : HOctantPoisson.Signs} {k : Index 4}
    (hk : k∈AdmissibleShortRetainedHSelection.selected q T K v e σ) :
    SelectedCoreNormalizedMass.parameterProduct σ v e k≤constant^3 := by
  have h := fun i=>stationary_bounds hk i
  unfold SelectedCoreNormalizedMass.parameterProduct
  calc
    _ ≤ constant*constant*constant := mul_le_mul
      (mul_le_mul (h 0).2 (h 1).2 (h 1).1.le constant_pos.le) (h 2).2 (h 2).1.le (by positivity [constant_pos])
    _ = _ := by ring

lemma product_le {q : ℕ} [NeZero q] {K : ℕ} {T σ : ℝ} {v : DyadicTailSummation.Index}
    {e : HOctantPoisson.Signs} {k : Index 4} (hT : 64*Real.pi≤T) (hσ : σ^2=1)
    (hv : v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T))
    (hk : k∈AdmissibleShortRetainedHSelection.selected q T K v e σ) :
    (∏i,scales k i)≤constant^4*((q:ℝ)*T)^20 := by
  calc
    _ ≤ ∏_i : Fin 4,constant*((q:ℝ)*T)^5 :=
      Finset.prod_le_prod₀ (fun i _=>(scales_pos k i).le) (fun i _=>scales_le hT hσ hv hk i)
    _ = _ := by simp;ring

/-- All geometric and real-contour losses are small powers of Q, with the exact
Delta^10*T main normalization retained. -/
theorem exists_bound (η : ℝ) (hη : 0≤η) :
    ∃C : ℝ,0<C ∧ ∀(q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (T Δ σ : ℝ) (K : ℕ) (v : DyadicTailSummation.Index) (e : HOctantPoisson.Signs) (k : Index 4),
      64*Real.pi≤T → 0≤Δ → σ^2=1 → v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T) →
      k∈AdmissibleShortRetainedHSelection.selected q T K v e σ →
      ‖AdmissibleShortRetainedHProfile.amplitude χ T Δ v (scales k)‖*Δ^9*
        (center q v.2 (scales k))^(-3/2:ℝ)/T*(∏i,scales k i^(1/2+η))*
        (q:ℝ)^(3/2+η)*(T^2/center q v.2 (scales k))^(1+η)≤
      C*‖AdmissibleShortHFullFamily.coefficient q v‖*Δ^10*T*((q:ℝ)*T)^(21*η) := by
  have hconst : 0<constant := constant_pos
  let D : ℝ := constant^4*(32*Real.pi)
  have hD : 0<D := by dsimp [D];positivity
  refine ⟨Real.sqrt (constant^3)*32*D^η,by positivity,?_⟩
  intro q _ χ T Δ σ K v e k hT hΔ hσ hv hk
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have hT0 : 0<T := lt_of_lt_of_le (by positivity) hT
  have hQ : 0<(q:ℝ)*T := mul_pos hq hT0
  have hP : 0<(∏i,scales k i) := Finset.prod_pos (fun i _=>scales_pos k i)
  have hX := center_pos q v.2 (scales k) (scales_pos k)
  have hU : 0<T^2/center q v.2 (scales k) := div_pos (sq_pos_of_pos hT0) hX
  have hu := u_le hT0 hX hk
  have hp := product_le hT hσ hv hk
  have hqu : (q:ℝ)*(T^2/center q v.2 (scales k))≤32*Real.pi*((q:ℝ)*T) :=
    (mul_le_mul_of_nonneg_left hu hq.le).trans_eq (by ring)
  have hbase : (∏i,scales k i)*(q:ℝ)*(T^2/center q v.2 (scales k))≤D*((q:ℝ)*T)^21 := by
    calc
      _ = (∏i,scales k i)*((q:ℝ)*(T^2/center q v.2 (scales k))) := by ring
      _ ≤ (constant^4*((q:ℝ)*T)^20)*(32*Real.pi*((q:ℝ)*T)) :=
        mul_le_mul hp hqu (mul_pos hq hU).le (by positivity)
      _ = _ := by dsimp [D];ring
  have hpow := Real.rpow_le_rpow (mul_pos (mul_pos hP hq) hU).le hbase hη
  rw [Real.mul_rpow hD.le (by positivity),←Real.rpow_natCast_mul hQ.le 21 η] at hpow
  norm_num only [Nat.cast_ofNat] at hpow
  have hs := Real.sqrt_le_sqrt (parameterProduct_le hk)
  rw [SelectedCoreNormalizedMass.shifted_mass χ hT0 hΔ hσ v e k (fun i=>(stationary_bounds hk i).1)]
  calc
    _ ≤ ‖AdmissibleShortHFullFamily.coefficient q v‖*Δ^10/Real.pi*
        Real.sqrt (constant^3)*(32*Real.pi*T)*(D^η*((q:ℝ)*T)^(21*η)) := by
      gcongr
    _ = _ := by field_simp [Real.pi_ne_zero]

end DirichletWeylBound.SelectedCoreLossBound
