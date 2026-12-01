module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortMinusSpatialUnit
public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortCompleteSumBound

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ShortMinusSpatialStationary
open Complex MeasureTheory Set CoupledPoissonWeight DyadicPoisson DyadicRescale NormalizedMinusEstimate
open TriplePhaseFourier
open scoped FourierTransform

/-- Genuine all-frequency three-dimensional spatial stationary phase with the true sinh resonance for the original MINUS short weight. -/
theorem exists_fourier_bound : ∃ C : ℝ, 0<C ∧
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (T Δ d c : ℝ)
      (n : DyadicSeries.Scale) (m : Fin 3 → ℝ),
      1≤Δ → Δ^2≤T → 0<d → 0<c →
      ‖𝓕 (ShortDyadicWeight.weight χ T Δ d c n true) (frequency c m)‖≤
        C*Δ*T*Real.sqrt (volumeScale n)*min 1 ((argumentScale n c)^(-1:ℝ)) := by
  obtain ⟨C,hC,hb⟩ := ShortMinusSpatialUnit.exists_bound
  refine ⟨C,hC,?_⟩
  intro q _ χ T Δ d c n m hΔ hDT hd hc
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have hY₁ : 0<firstScale q n := div_pos (scales_pos n 0) hq
  have hY₂ : 0<secondScale q d n :=
    div_pos (mul_pos (mul_pos (sq_pos_of_pos hd) (scales_pos n 1)) (scales_pos n 2)) (sq_pos_of_pos hq)
  have hX : 0<argumentScale n c := div_pos (Real.sqrt_pos.mpr (volumeScale_pos n)) hc
  have hb' := hb χ T Δ (firstScale q n) (secondScale q d n) (argumentScale n c)
    (fun i => m i*scales n i/c) hΔ (by nlinarith) hY₁ hY₂ hX
  rw [ShortMinusSpatialIdentity.fourier_scale,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (mul_le_mul_of_nonneg_left hb' (Real.sqrt_nonneg _)).trans_eq (by ring)

/-- Every real Euclidean Fourier frequency is included, with no sign or size restriction. -/
theorem exists_physical_bound : ∃ C : ℝ, 0<C ∧
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (T Δ d c : ℝ)
      (n : DyadicSeries.Scale) (ξ : Space),
      1≤Δ → Δ^2≤T → 0<d → 0<c →
      ‖𝓕 (ShortDyadicWeight.weight χ T Δ d c n true) ξ‖≤
        C*Δ*T*Real.sqrt (volumeScale n)*min 1 ((argumentScale n c)^(-1:ℝ)) := by
  obtain ⟨C,hC,hb⟩ := exists_fourier_bound
  refine ⟨C,hC,?_⟩
  intro q _ χ T Δ d c n ξ hΔ hDT hd hc
  have h := hb q χ T Δ d c n (fun i => c*ξ i) hΔ hDT hd hc
  have he : frequency c (fun i => c*ξ i)=ξ := by
    ext i
    change c*ξ i/c=ξ i
    field_simp
  simpa only [he] using h

/-- The actual complete-sum/c Poisson term inherits the same all-frequency MINUS saving. -/
theorem exists_term_bound : ∃ C : ℝ, 0<C ∧
    ∀ (q r : ℕ) [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q) (T Δ d : ℝ)
      (n : DyadicSeries.Scale) (m : Fin 3 → ℤ),
      1≤Δ → Δ^2≤T → 0<d →
      ‖ShortDyadicPoisson.term (r:=r) χ T Δ d n true m‖≤
        C*Δ*T*Real.sqrt (volumeScale n)*min 1 ((argumentScale n ((q*r:ℕ):ℝ))^(-1:ℝ)) := by
  obtain ⟨C,hC,hb⟩ := exists_physical_bound
  refine ⟨C,hC,?_⟩
  intro q r _ _ χ T Δ d n m hΔ hDT hd
  have hc : (0:ℝ)<(q*r:ℕ) := by exact_mod_cast NeZero.pos (q*r)
  exact (ShortCompleteSumBound.norm_term_le χ T Δ d n true m).trans
    (hb q χ T Δ d ((q*r:ℕ):ℝ) n _ hΔ hDT hd hc)

end DirichletWeylBound.ShortMinusSpatialStationary
