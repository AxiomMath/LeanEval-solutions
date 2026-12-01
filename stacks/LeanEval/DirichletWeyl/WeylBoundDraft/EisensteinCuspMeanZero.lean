module

public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinCuspDecay
public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinStripGreen

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

namespace DirichletWeylBound.EisensteinCuspMeanZero

open Complex MeasureTheory EisensteinStripGreen EisensteinSpatialKernel EisensteinSpatialDerivatives
open EisensteinContinuedLaplacian EisensteinNonzeroContinuation EisensteinFourierJetBounds
open EisensteinCuspDecay EisensteinCentralRegularization EisensteinCentralContinuation
open FourierBesselSpatialJets

/-- Every actual nonconstant spatial Fourier jet has zero horizontal average. -/
theorem integral_termJet {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ)
    (n : ℤ) (j : Fin 6) (y : ℝ) : (∫ x in (0 : ℝ)..1, termJet χ n s j (x,y)) = 0 := by
  by_cases hn : n=0
  · simp only [termJet,hn,ite_true,intervalIntegral.integral_zero]
  · simp only [termJet,ite_eq_right hn,modeJet]
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_mul_const,
      PoincareFourier.integral_phase_int]
    simp [hn]

/-- The horizontal integral commutes with the actual absolutely dominated derivative series. -/
theorem integral_sumJet {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ)
    (j : Fin 6) {y : ℝ} (hy : 0 < y) : (∫ x in (0 : ℝ)..1, sumJet χ s j (x,y)) = 0 := by
  obtain ⟨M,hM,hb⟩ := compact_majorant χ (isCompact_singleton (x := s))
    (continuousOn_singleton _ _) (b := y) hy
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence (a := (0 : ℝ)) (b := 1)
    (μ := volume) (F := fun n x => termJet χ n s j (x,y)) (f := fun x => sumJet χ s j (x,y))
    (fun n _ => M n)
    (fun n => (continuous_x (continuousOn_termJet χ n s j) hy).aestronglyMeasurable)
    (fun n => Filter.Eventually.of_forall (fun x _ => hb n s (Set.mem_singleton s) (x,y) ⟨le_rfl,le_rfl⟩ j))
    (Filter.Eventually.of_forall (fun _ _ => hM))
    (intervalIntegrable_const)
    (Filter.Eventually.of_forall (fun x _ => (summable_jet χ s j (x,y) hy).hasSum))
  simp only [integral_termJet] at h
  exact h.unique hasSum_zero

theorem integral_nonzeroPart {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ)
    {y : ℝ} (hy : 0 < y) : (∫ x in (0 : ℝ)..1, nonzeroPart χ s (x,y)) = 0 := by
  have he : (fun x => nonzeroPart χ s (x,y)) = (fun x => sumJet χ s 0 (x,y)) :=
    funext (fun x => nonzeroPart_eq_sumJet χ s (x,y) hy)
  rw [he,integral_sumJet χ s 0 hy]

theorem integral_nonzeroPart_y {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ)
    {y : ℝ} (hy : 0 < y) : (∫ x in (0 : ℝ)..1, deriv (fun y => nonzeroPart χ s (x,y)) y) = 0 := by
  simp only [partial_y χ s _ y hy]
  exact integral_sumJet χ s 2 hy

theorem integral_centralTail {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ^2=1) (s : ℂ) {y : ℝ} (hy : 0 < y) :
    (∫ x in (0 : ℝ)..1, centralTail χ s (x,y)) = 0 := by
  by_cases hs : s=1/2
  · subst s
    simp only [centralTail,centralPrefactor_half,zero_mul,intervalIntegral.integral_zero]
  · calc
      _ = ∫ x in (0 : ℝ)..1, nonzeroPart χ s (x,y) :=
        intervalIntegral.integral_congr (fun _ _ => centralTail_eq_nonzeroPart χ hχ hs hy)
      _ = 0 := integral_nonzeroPart χ s hy

theorem integral_centralTail_y {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ^2=1) (s : ℂ) {y : ℝ} (hy : 0 < y) :
    (∫ x in (0 : ℝ)..1, deriv (fun y => centralTail χ s (x,y)) y) = 0 := by
  by_cases hs : s=1/2
  · subst s
    simp only [centralTail,centralPrefactor_half,zero_mul,deriv_const,intervalIntegral.integral_zero]
  · have he : ∀ x : ℝ, deriv (fun y => centralTail χ s (x,y)) y = sumJet χ s 2 (x,y) := by
      intro x
      rw [centralTail_partial_y χ hχ s x y hy]
      apply tsum_congr
      intro n
      exact centralJet_eq_termJet χ hχ hs n 2 (x,y)
    simp only [he]
    exact integral_sumJet χ s 2 hy

end DirichletWeylBound.EisensteinCuspMeanZero
