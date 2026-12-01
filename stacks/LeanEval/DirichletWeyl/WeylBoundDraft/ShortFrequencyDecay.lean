module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortUniformLattice
public import LeanEval.DirichletWeyl.WeylBoundDraft.AnisotropicLatticeWeight
public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortSpatialStationary
public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortMinusSpatialStationary

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ShortFrequencyDecay
open Complex MeasureTheory Set CoupledPoissonWeight DyadicPoisson DyadicRescale NormalizedMinusEstimate
open MultidimensionalPoisson
open scoped FourierTransform

def radius (X : ℝ) : ℝ := max 1 (max X X⁻¹)
def ratios (n : DyadicSeries.Scale) (c : ℝ) (i : Fin 3) : ℝ := scales n i/c
def saving (b : Bool) (X : ℝ) : ℝ := if b then min 1 (X^(-1:ℝ)) else min 1 (X^(-3/2:ℝ))

lemma radius_bounds {X : ℝ} (hX : 0<X) : 1≤radius X ∧ (radius X)⁻¹≤X ∧ X≤radius X := by
  have hR : 1≤radius X := le_max_left _ _
  have hI : X⁻¹≤radius X := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨hR,?_,(le_max_left _ _).trans (le_max_right _ _)⟩
  simpa only [inv_inv] using (inv_le_inv₀ (zero_lt_one.trans_le hR) (inv_pos.mpr hX)).mpr hI

lemma ratios_pos (n : DyadicSeries.Scale) {c : ℝ} (hc : 0<c) (i : Fin 3) : 0<ratios n c i :=
  div_pos (scales_pos n i) hc

lemma saving_nonneg (b : Bool) {X : ℝ} (hX : 0≤X) : 0≤saving b X := by
  cases b <;> simp only [saving,Bool.false_eq_true,ite_true,ite_false] <;>
    exact le_min zero_le_one (Real.rpow_nonneg hX _)

lemma product_decay (k : ℕ) (hk : 0<k) (n : DyadicSeries.Scale) (c : ℝ) (m : Fin 3 → ℤ) :
    (1+‖scale n (latticePoint 3 c⁻¹ m)‖)^(-((6*k:ℕ):ℝ))≤
      (AnisotropicLatticeWeight.weight (ratios n c) m)^k := by
  let ξ := scale n (latticePoint 3 c⁻¹ m)
  have h := RescaledMinusFourier.joint_decay_le_product ξ (by norm_num : (0:ℝ)<1)
    (by exact_mod_cast (show 0<2*k by omega) : (0:ℝ)<2*k)
  have hleft : -(3*(2*(k:ℝ)))=-((6*k:ℕ):ℝ) := by push_cast;ring
  simp only [div_one,hleft] at h
  apply h.trans_eq
  have he (i : Fin 3) : (1+|ξ i|)^(-(2*(k:ℝ)))=(AnisotropicLatticeWeight.line (ratios n c i) (m i))^k := by
    have hf : ξ i=ratios n c i*(m i:ℝ) := by
      simp only [ξ,scale_apply,latticePoint_apply,ratios,div_eq_mul_inv,mul_assoc]
    rw [hf,show 2*(k:ℝ)=((2*k:ℕ):ℝ) by push_cast;ring,
      Real.rpow_neg (by positivity),Real.rpow_natCast,pow_mul,←inv_pow]
    simp only [AnisotropicLatticeWeight.line,one_div]
  simp_rw [he]
  rw [Finset.prod_pow]
  rfl

/-- Genuine arbitrary-order decay with all original anisotropic physical lattice scales. -/
theorem exists_decay (k : ℕ) (hk : 0<k) : ∃C : ℝ,0<C ∧
    ∀(q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (T Δ d c : ℝ) (n : DyadicSeries.Scale),
      1≤Δ → Δ^2≤T → 0<d → 0<c → ∀(b : Bool)(m : Fin 3 → ℤ),
      ‖𝓕 (ShortDyadicWeight.weight χ T Δ d c n b) (latticePoint 3 c⁻¹ m)‖≤
        C*Real.sqrt (volumeScale n)*(radius (argumentScale n c))^(12*k+1)*T^(6*k+3)*
          (AnisotropicLatticeWeight.weight (ratios n c) m)^k := by
  obtain ⟨C,hC,hb⟩ := ShortUniformFourier.decay_bound (6*k)
  refine ⟨C,hC,?_⟩
  intro q _ χ T Δ d c n hΔ hDT hd hc b m
  have hT : 0≤T := by nlinarith
  have hX : 0<argumentScale n c := div_pos (Real.sqrt_pos.mpr (volumeScale_pos n)) hc
  obtain ⟨hR,hXl,hXu⟩ := radius_bounds hX
  obtain ⟨hY₁,hY₂⟩ := ShortUniformSeminorm.positive_scales (q:=q) hd n
  rw [ShortUniformLattice.fourier_scale,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  have h := hb q χ T Δ (radius (argumentScale n c)) _ _ _ hΔ hDT hR hXl hXu hY₁ hY₂ b (scale n (latticePoint 3 c⁻¹ m))
  calc
    _ ≤ Real.sqrt (volumeScale n)*(C*(radius (argumentScale n c))^(2*(6*k)+1)*T^(6*k+3)*
        (1+‖scale n (latticePoint 3 c⁻¹ m)‖)^(-((6*k:ℕ):ℝ))) := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt (volumeScale n)*(C*(radius (argumentScale n c))^(2*(6*k)+1)*T^(6*k+3)*
        (AnisotropicLatticeWeight.weight (ratios n c) m)^k) := by
      gcongr
      exact product_decay k hk n c m
    _ = _ := by rw [show 2*(6*k)+1=12*k+1 by omega];ring

/-- Both original stationary bounds, retaining their distinct spatial savings. -/
theorem exists_stationary : ∃C : ℝ,0<C ∧
    ∀(q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (T Δ d c : ℝ) (n : DyadicSeries.Scale),
      1≤Δ → Δ^2≤T → 0<d → 0<c → ∀(b : Bool)(ξ : Space),
      ‖𝓕 (ShortDyadicWeight.weight χ T Δ d c n b) ξ‖≤
        C*Δ*T*Real.sqrt (volumeScale n)*saving b (argumentScale n c) := by
  obtain ⟨A,hA,hAb⟩ := ShortSpatialStationary.exists_physical_bound
  obtain ⟨B,hB,hBb⟩ := ShortMinusSpatialStationary.exists_physical_bound
  refine ⟨A+B,by positivity,?_⟩
  intro q _ χ T Δ d c n hΔ hDT hd hc b ξ
  have hT : 0≤T := by nlinarith
  have hX : 0<argumentScale n c := div_pos (Real.sqrt_pos.mpr (volumeScale_pos n)) hc
  have hS := saving_nonneg b hX.le
  have hD : 0≤Δ := by linarith
  cases b
  · dsimp [saving] at hS
    exact (hAb q χ T Δ d c n ξ hΔ hDT hd hc).trans (by dsimp [saving];gcongr;linarith)
  · dsimp [saving] at hS
    exact (hBb q χ T Δ d c n ξ hΔ hDT hd hc).trans (by dsimp [saving];gcongr;linarith)

end DirichletWeylBound.ShortFrequencyDecay
