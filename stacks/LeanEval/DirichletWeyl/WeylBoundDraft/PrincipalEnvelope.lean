module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ScaledMomentEnvelope
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrincipalShearMean

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PrincipalEnvelope
open Complex Real MeasureTheory Set DualLProduct

/-- The genuine whole-line dual slice with a smooth scaled envelope retains sharp
R^(1/2+epsilon) growth, including both infinite tails. -/
theorem exists_envelope_bound (c ε : ℝ) (hc : 0 < c) (hc2 : c < 1/2) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q], q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ (v : Fin 4 → ℝ), ∀ R : ℝ, 1 ≤ R →
      Integrable (fun t : ℝ => (‖DualAllPrimes.principal χ (verticalSlice (fun _ => 1-c) v t)‖/(1+|t|)^(1/2 : ℝ))/(1+|t|/R)^4) ∧
      (∫ t : ℝ, (‖DualAllPrimes.principal χ (verticalSlice (fun _ => 1-c) v t)‖/(1+|t|)^(1/2 : ℝ))/(1+|t|/R)^4) ≤
        C*(q : ℝ)^(c+ε)*(1+∑ i : Fin 4, |v i|)^(1+ε)*R^(1/2+ε) := by
  obtain ⟨C,hC,hbound⟩ := PrincipalShearMean.exists_mean_bound c ε hc hc2 hε
  obtain ⟨K,hK,hweight⟩ := ScaledMomentEnvelope.exists_envelope_bound (1+ε) (1/2) (by norm_num) (by linarith) (by linarith)
  refine ⟨K*C,mul_pos hK hC,?_⟩
  intro q _ hq χ hχ v R hR
  let V : ℝ := ∑ i : Fin 4, |v i|
  have hV : 0 ≤ V := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have hcont := (PrincipalShearMean.continuous_slice hq χ hχ c hc hc2 v).norm
  obtain ⟨hi,h⟩ := hweight (fun t => ‖DualAllPrimes.principal χ (verticalSlice (fun _ => 1-c) v t)‖) hcont
    (fun t => norm_nonneg _) (C*(q : ℝ)^(c+ε)*(1+V)^(1+ε)) (by positivity) (by
      intro T hT
      apply (hbound q hq χ hχ T hT v).trans
      have hp : (T+V)^(1+ε) ≤ (T*(1+V))^(1+ε) := by
        apply Real.rpow_le_rpow (by positivity) (by nlinarith) (by linarith)
      calc
        _ ≤ (C*(q : ℝ)^(c+ε))*(T*(1+V))^(1+ε) := mul_le_mul_of_nonneg_left hp (by positivity)
        _ = _ := by rw [Real.mul_rpow (by positivity) (by positivity)]; ring) R hR
  refine ⟨hi,?_⟩
  dsimp only [V] at h
  rw [show (1 : ℝ)+ε-1/2 = 1/2+ε by ring] at h
  convert h using 1; ring

/-- A measurable amplitude controlled by the true scaled envelope is fully integrable
against the genuine dual slice, with no imposed spectral support. -/
theorem integral_norm_le {q : ℕ} [NeZero q] (hq : q.IsCubeFree')
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (c : ℝ) (hc : 0 < c) (hc2 : c < 1/2)
    (v : Fin 4 → ℝ) {R B D : ℝ} (hB : 0 ≤ B)
    (hi : Integrable (fun t : ℝ => (‖DualAllPrimes.principal χ (verticalSlice (fun _ => 1-c) v t)‖/(1+|t|)^(1/2 : ℝ))/(1+|t|/R)^4))
    (hb : (∫ t : ℝ, (‖DualAllPrimes.principal χ (verticalSlice (fun _ => 1-c) v t)‖/(1+|t|)^(1/2 : ℝ))/(1+|t|/R)^4) ≤ D)
    {g : ℝ → ℂ} (hg : AEStronglyMeasurable g)
    (hgb : ∀ t : ℝ, ‖g t‖ ≤ (B/(1+|t|)^(1/2 : ℝ))/(1+|t|/R)^4) :
    Integrable (fun t => g t*DualAllPrimes.principal χ (verticalSlice (fun _ => 1-c) v t)) ∧
    (∫ t : ℝ, ‖g t*DualAllPrimes.principal χ (verticalSlice (fun _ => 1-c) v t)‖) ≤ B*D := by
  have hm := hg.mul (PrincipalShearMean.continuous_slice hq χ hχ c hc hc2 v).aestronglyMeasurable
  have hp (t : ℝ) : ‖g t*DualAllPrimes.principal χ (verticalSlice (fun _ => 1-c) v t)‖ ≤
      B*((‖DualAllPrimes.principal χ (verticalSlice (fun _ => 1-c) v t)‖/(1+|t|)^(1/2 : ℝ))/(1+|t|/R)^4) := by
    rw [norm_mul]
    calc
      _ ≤ ((B/(1+|t|)^(1/2 : ℝ))/(1+|t|/R)^4)*‖DualAllPrimes.principal χ (verticalSlice (fun _ => 1-c) v t)‖ :=
        mul_le_mul_of_nonneg_right (hgb t) (norm_nonneg _)
      _ = _ := by ring
  have hgi := (hi.const_mul B).mono' hm (Filter.Eventually.of_forall hp)
  refine ⟨hgi,?_⟩
  calc
    _ ≤ ∫ t : ℝ, B*((‖DualAllPrimes.principal χ (verticalSlice (fun _ => 1-c) v t)‖/(1+|t|)^(1/2 : ℝ))/(1+|t|/R)^4) :=
      integral_mono hgi.norm (hi.const_mul B) hp
    _ = B*(∫ t : ℝ, (‖DualAllPrimes.principal χ (verticalSlice (fun _ => 1-c) v t)‖/(1+|t|)^(1/2 : ℝ))/(1+|t|/R)^4) := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hb hB

end DirichletWeylBound.PrincipalEnvelope
