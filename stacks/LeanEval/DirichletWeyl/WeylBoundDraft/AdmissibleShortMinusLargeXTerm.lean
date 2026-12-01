module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortZeroSupport
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortCompleteSumBound

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortMinusLargeXTerm
open Complex Real MeasureTheory Set CoupledPoissonWeight DyadicRescale NormalizedMinusEstimate DyadicPoisson
open scoped FourierTransform

/-- Genuine original MINUS weight at every Fourier frequency, beyond its resonance region. -/
theorem exists_weight_bound (δ B : ℝ) (hδ : 0<δ) : ∃C : ℝ,0<C ∧
    ∀(q : ℕ)[NeZero q](χ : DirichletCharacter ℂ q)(T Δ d c : ℝ)(n : DyadicSeries.Scale),
      1≤T → T^δ≤Δ → Δ^2≤T → 0<d → 0<c → 4*T<argumentScale n c →
      ∀m : Fin 3→ℝ,‖𝓕 (AdmissibleShortDyadicWeight.weight χ T Δ d c n true) (TriplePhaseFourier.frequency c m)‖≤
        C*Real.sqrt (volumeScale n)*T^(-B) := by
  obtain ⟨C,hC,hc⟩ := AdmissibleShortZeroSupport.exists_minus_outside δ B hδ
  refine ⟨C,hC,?_⟩
  intro q inst χ T Δ d c n hT hΔ hDT hd hc0 hX m
  have hq : (0:ℝ)<q := Nat.cast_pos.mpr (NeZero.pos q)
  have hY₁ : 0<firstScale q n := by unfold firstScale;exact div_pos (scales_pos n 0) hq
  have hY₂ : 0<secondScale q d n := by
    unfold secondScale
    exact div_pos (mul_pos (mul_pos (sq_pos_of_pos hd) (scales_pos n 1)) (scales_pos n 2)) (sq_pos_of_pos hq)
  have hX0 : 0<argumentScale n c := div_pos (Real.sqrt_pos.mpr (volumeScale_pos n)) hc0
  have hb := hc χ T Δ (firstScale q n) (secondScale q d n) (argumentScale n c) hT hΔ hDT hY₁ hY₂ hX0
    (Or.inr hX) (TriplePhaseFourier.frequency 1 (fun i=>m i*scales n i/c))
  rw [AdmissibleShortMinusSpatialIdentity.fourier_scale,norm_mul,Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact (mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _)).trans_eq (by ring)

/-- Every original integer Poisson summand retains arbitrary height saving; no principal
or nonprincipal projection is taken. -/
theorem exists_term_bound (δ B : ℝ)(hδ : 0<δ) : ∃C : ℝ,0<C ∧
    ∀(q r : ℕ)[NeZero q][NeZero r](χ : DirichletCharacter ℂ q)(T Δ d : ℝ)(n : DyadicSeries.Scale),
      1≤T → T^δ≤Δ → Δ^2≤T → 0<d → 4*T<argumentScale n ((q*r:ℕ):ℝ) →
      ∀m : HOctantPoisson.Frequency,‖AdmissibleShortDyadicPoisson.term (r:=r) χ T Δ d n true m‖≤
        C*Real.sqrt (volumeScale n)*T^(-B) := by
  obtain ⟨C,hC,hc⟩ := exists_weight_bound δ B hδ
  refine ⟨C,hC,?_⟩
  intro q r iq ir χ T Δ d n hT hΔ hDT hd hX m
  have hfreq : TriplePhaseFourier.frequency ((q*r:ℕ):ℝ) (fun i=>(m i:ℝ))=
      MultidimensionalPoisson.latticePoint 3 (((q*r:ℕ):ℝ)⁻¹) m := by ext i;change (m i:ℝ)/_=(_⁻¹)*(m i:ℝ);ring
  apply (AdmissibleShortCompleteSumBound.norm_term_le χ T Δ d n true m).trans
  rw [←hfreq]
  exact hc q χ T Δ d ((q*r:ℕ):ℝ) n hT hΔ hDT hd (by exact_mod_cast NeZero.pos (q*r)) hX _

end DirichletWeylBound.AdmissibleShortMinusLargeXTerm
