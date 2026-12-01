module

public import LeanEval.DirichletWeyl.WeylBoundDraft.DyadicPoisson
public import LeanEval.DirichletWeyl.WeylBoundDraft.CoupledMinusDecay

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.DyadicMinusBound

open Complex MeasureTheory CoupledPoissonWeight DyadicPoisson

/-- Exact matching of the genuine shared-t integrands, including spectral normalization. -/
theorem integrand_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (T d c : ℝ)
    (n : DyadicSeries.Scale) (t : ℝ) (x : Space) :
    CompactCoupledWeight.integrand (DyadicPoisson.cutoff n) χ T d c minusKernel t x =
      (value n x : ℂ) * CoupledMinusDecay.integrand χ T
        (firstVariable q x) (secondVariable q d x) (besselArgument c x) t := by
  unfold CompactCoupledWeight.integrand CompactCoupledWeight.spatial
    DyadicPoisson.cutoff CoupledMinusDecay.integrand
    MinusBesselTransform.integrand amplitude afePair minusKernel spectralFactor
  dsimp only
  rw [SpectralTest.lowTest_real]
  have he : 2*I*(t : ℂ) = I*((2*t : ℝ) : ℂ) := by push_cast; ring
  rw [he]
  push_cast
  ring

/-- The same integrated kernel as the proved rapid-decay transform, with cutoff outside only. -/
theorem minus_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (T d c : ℝ)
    (n : DyadicSeries.Scale) (x : Space) :
    minus χ T d c n x = (value n x : ℂ) * CoupledMinusDecay.transform χ T
      (firstVariable q x) (secondVariable q d x) (besselArgument c x) := by
  unfold minus CompactCoupledWeight.integrated CoupledMinusDecay.transform
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun t => integrand_eq χ T d c n t x)

theorem value_nonneg (n : DyadicSeries.Scale) (x : Space) : 0 ≤ value n x :=
  DyadicSeries.weight_nonneg _ _

theorem value_le_one (n : DyadicSeries.Scale) (x : Space) : value n x ≤ 1 := by
  unfold value DyadicSeries.weight
  have h0 := DyadicPartition.window_le_one (x 0/(2 : ℝ)^n.1.1)
  have h1 := DyadicPartition.window_le_one (x 1/(2 : ℝ)^n.1.2)
  have h2 := DyadicPartition.window_le_one (x 2/(2 : ℝ)^n.2)
  have h01 : DyadicPartition.piece n.1.1 (x 0) * DyadicPartition.piece n.1.2 (x 1) ≤ 1 :=
    (mul_le_mul_of_nonneg_right h0 (DyadicPartition.piece_nonneg _ _)).trans (by simpa only [one_mul,DyadicPartition.piece] using h1)
  exact (mul_le_mul_of_nonneg_right h01 (DyadicPartition.piece_nonneg _ _)).trans (by simpa only [one_mul,DyadicPartition.piece] using h2)

/-- Uniform decay of the actual spatial minus weight on its positive domain. -/
theorem exists_minus_decay (A : ℝ) (hA : 0 < A) : ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (T d c : ℝ)
      (n : DyadicSeries.Scale) (x : Space), 1 ≤ T → 0 < d → 0 < c → x ∈ positive →
      1 ≤ besselArgument c x →
      ‖minus χ T d c n x‖ ≤ C*T^3*(1+besselArgument c x/T)^(-A) := by
  obtain ⟨C,hC,hbound⟩ := CoupledMinusDecay.exists_transform_decay A hA
  refine ⟨C,hC,?_⟩
  intro q _ χ T d c n x hT hd _hc hx harg
  rw [minus_eq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (value_nonneg n x)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (value_le_one n x)).trans
    (hbound q χ T (firstVariable q x) (secondVariable q d x) (besselArgument c x)
      hT (firstVariable_pos hx) (secondVariable_pos hd hx) harg)

end DirichletWeylBound.DyadicMinusBound
