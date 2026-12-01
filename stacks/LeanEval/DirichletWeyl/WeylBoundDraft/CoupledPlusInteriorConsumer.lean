module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CoupledPlusInterior
public import LeanEval.DirichletWeyl.WeylBoundDraft.InteriorShiftLoss
public import LeanEval.DirichletWeyl.WeylBoundDraft.DyadicRescale

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.CoupledPlusInteriorConsumer

open Complex MeasureTheory Set Filter CoupledPoissonWeight
open scoped Topology

/-- The epsilon and polynomial-range constants are fixed before the conductor and height. -/
theorem exists_mixed_derivative_power_loss {ε L : ℝ} (hε : 0 < ε) (hL : 0 ≤ L) (l m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (Q T y₁ y₂ x : ℝ),
      1 ≤ Q → 1 ≤ T → T ≤ Q → 0 < y₁ → 0 < y₂ → 0 < x → Q^(-L) ≤ x →
      y₁^l*y₂^m*‖iteratedDeriv m (fun y₂ => iteratedDeriv l (fun y₁ =>
        CoupledPlusInterior.transform χ T y₁ y₂ x) y₁) y₂‖ ≤ C*x*T*Q^ε := by
  obtain ⟨C,hC,hb⟩ := CoupledPlusInterior.exists_mixed_derivative_bound
    (InteriorShiftLoss.shift_pos hε hL) (InteriorShiftLoss.shift_lt_half ε L) l m
  refine ⟨C,hC,?_⟩
  intro q χ Q T y₁ y₂ x hQ hT hTQ hy₁ hy₂ hx hxQ
  calc
    _ ≤ C*x^(1-2*InteriorShiftLoss.shift ε L)*T^(1+2*InteriorShiftLoss.shift ε L) := hb χ T y₁ y₂ x hT hy₁ hy₂ hx
    _ = C*(x^(1-2*InteriorShiftLoss.shift ε L)*T^(1+2*InteriorShiftLoss.shift ε L)) := by ring
    _ ≤ C*(x*T*Q^ε) := mul_le_mul_of_nonneg_left
      (InteriorShiftLoss.chosen_power_loss hε hL hQ hT hTQ hx hxQ) hC.le
    _ = _ := by ring

lemma compact_integrand_eq {q : ℕ} (φ : CompactCoupledWeight.Cutoff) (χ : DirichletCharacter ℂ q)
    (T d c t : ℝ) (x : Space) :
    CompactCoupledWeight.integrand φ χ T d c plusKernel t x =
      (φ.value x : ℂ)*CoupledPlusInterior.integrand χ T
        (firstVariable q x) (secondVariable q d x) (besselArgument c x) t := by
  unfold CompactCoupledWeight.integrand CompactCoupledWeight.spatial
    CoupledPlusInterior.integrand PlusBesselTransform.kernel amplitude afePair plusKernel spectralFactor
  dsimp only
  rw [SpectralTest.lowTest_real]
  have he : 2*I*(t : ℂ) = I*((2*t : ℝ) : ℂ) := by push_cast; ring
  rw [he]
  push_cast
  ring

/-- The positive 2i factor in the Bessel transform is explicit in the actual spatial weight. -/
lemma compact_plus_eq {q : ℕ} (φ : CompactCoupledWeight.Cutoff) (χ : DirichletCharacter ℂ q)
    (T d c : ℝ) (x : Space) :
    (2*I)*CompactCoupledWeight.integrated φ χ T d c plusKernel x =
      (φ.value x : ℂ)*CoupledPlusInterior.transform χ T
        (firstVariable q x) (secondVariable q d x) (besselArgument c x) := by
  unfold CompactCoupledWeight.integrated
  simp_rw [compact_integrand_eq]
  rw [integral_const_mul,CoupledPlusInterior.transform]
  ring

lemma normalized_plus_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (T d c : ℝ)
    (n : DyadicSeries.Scale) (x : Space) :
    (2*I)*NormalizedDyadicWeight.plus χ T d c n x =
      ((DyadicPoisson.value n x/Real.sqrt (x 0*x 1*x 2) : ℝ) : ℂ)*CoupledPlusInterior.transform χ T
        (firstVariable q x) (secondVariable q d x) (besselArgument c x) := by
  rw [NormalizedDyadicWeight.plus,compact_plus_eq,NormalizedDyadicWeight.cutoff_value_eq]

/-- Exact fixed-profile rescaling, including the original cubic square-root normalizer. -/
lemma normalized_plus_scale {q : ℕ} (χ : DirichletCharacter ℂ q) (T d c : ℝ)
    (n : DyadicSeries.Scale) (u : Space) :
    (2*I)*NormalizedDyadicWeight.plus χ T d c n (DyadicRescale.scale n u) =
      ((DyadicRescale.profile u/Real.sqrt (NormalizedMinusEstimate.volumeScale n) : ℝ) : ℂ)*
        CoupledPlusInterior.transform χ T (DyadicRescale.firstScale q n*u 0)
          (DyadicRescale.secondScale q d n*(u 1*u 2))
          (4*Real.pi*NormalizedMinusEstimate.argumentScale n c*Real.sqrt (u 0*u 1*u 2)) := by
  rw [NormalizedDyadicWeight.plus,compact_plus_eq,DyadicRescale.normalized_cutoff_scale,
    DyadicRescale.firstVariable_scale,DyadicRescale.secondVariable_scale,DyadicRescale.besselArgument_scale]

/-- Actual normalized plus weight on the paper's polynomial modulus range, uniform in dyadic cutoffs. -/
theorem exists_normalized_plus_power_loss {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d c : ℝ)
      (n : DyadicSeries.Scale) (x : Space), 1 ≤ T → 0 < d → 0 < c → x ∈ positive →
      1 ≤ x 0*x 1*x 2 → c ≤ ((q : ℝ)*T)^100 →
      ‖NormalizedDyadicWeight.plus χ T d c n x‖ ≤ C*(T/c)*((q : ℝ)*T)^ε := by
  obtain ⟨C,hC,hb⟩ := CoupledPlusInterior.exists_transform_bound
    (InteriorShiftLoss.shift_pos hε (by norm_num : (0 : ℝ) ≤ 100)) (InteriorShiftLoss.shift_lt_half ε 100)
  refine ⟨2*Real.pi*C,by positivity,?_⟩
  intro q _ χ T d c n x hT hd hc hx hN hcQ
  have hq : 1 ≤ (q : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have harg := besselArgument_pos hc hx
  have hF := hb χ T (firstVariable q x) (secondVariable q d x) (besselArgument c x)
    hT (firstVariable_pos hx) (secondVariable_pos hd hx) harg
  have hl := InteriorShiftLoss.dyadic_power_loss hε hq hT hN hc hcQ
  have hF' : ‖CoupledPlusInterior.transform χ T (firstVariable q x) (secondVariable q d x) (besselArgument c x)‖ ≤
      C*(besselArgument c x*T*((q : ℝ)*T)^ε) := by
    apply hF.trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hl hC.le
  have hs : 0 < Real.sqrt (x 0*x 1*x 2) := Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one hN)
  have he := congrArg norm (normalized_plus_eq χ T d c n x)
  simp only [norm_mul,norm_ofNat,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (DyadicMinusBound.value_nonneg n x) hs.le)] at he
  have hv : DyadicPoisson.value n x/Real.sqrt (x 0*x 1*x 2) ≤ 1/Real.sqrt (x 0*x 1*x 2) :=
    div_le_div_of_nonneg_right (DyadicMinusBound.value_le_one n x) hs.le
  have hb' : 2*‖NormalizedDyadicWeight.plus χ T d c n x‖ ≤
      2*((2*Real.pi*C)*(T/c)*((q : ℝ)*T)^ε) := by
    calc
      _ = (DyadicPoisson.value n x/Real.sqrt (x 0*x 1*x 2))*
          ‖CoupledPlusInterior.transform χ T (firstVariable q x) (secondVariable q d x) (besselArgument c x)‖ := he
      _ ≤ (1/Real.sqrt (x 0*x 1*x 2))*(C*(besselArgument c x*T*((q : ℝ)*T)^ε)) :=
        mul_le_mul hv hF' (norm_nonneg _) (by positivity)
      _ = _ := by unfold besselArgument; field_simp; ring
  linarith

end DirichletWeylBound.CoupledPlusInteriorConsumer
