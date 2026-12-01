module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ScaledMomentEnvelope
public import LeanEval.DirichletWeyl.WeylBoundDraft.WeightedDualSlice

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.EnvelopedDualSlice
open Complex Real MeasureTheory Set DualLProduct

/-- The genuine whole-line dual slice with a smooth scaled envelope retains sharp
R^(1/2+epsilon) growth, including both infinite tails. -/
theorem exists_envelope_bound {A : ℝ} (hA : 2 ≤ A)
    (hprime : PrimeFieldCharacterSumBound A) (a ε : ℝ) (ha : 1/2 < a) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q], q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ (w : (ZMod q)ˣ)
      (σ v : Fin 4 → ℝ), (∀ i, a ≤ σ i) → ∀ R : ℝ, 1 ≤ R →
      Integrable (fun t : ℝ => (‖SignedHDual.nonprincipal χ w (verticalSlice σ v t)‖/(1+|t|)^(1/2 : ℝ))/(1+|t|/R)^4) ∧
      (∫ t : ℝ, (‖SignedHDual.nonprincipal χ w (verticalSlice σ v t)‖/(1+|t|)^(1/2 : ℝ))/(1+|t|/R)^4) ≤
        C*(q : ℝ)^(3/2+ε)*(1+∑ i : Fin 4, |v i|)^(1+ε)*R^(1/2+ε) := by
  obtain ⟨C,hC,hbound⟩ := SignedHDual.exists_nonprincipal_moment_bound hA hprime a ε ha hε
  obtain ⟨K,hK,hweight⟩ := ScaledMomentEnvelope.exists_envelope_bound (1+ε) (1/2) (by norm_num) (by linarith) (by linarith)
  refine ⟨K*C,mul_pos hK hC,?_⟩
  intro q _ hq χ hχ w σ v hσ R hR
  let V : ℝ := ∑ i : Fin 4, |v i|
  have hV : 0 ≤ V := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have hc := (WeightedDualSlice.continuous_slice hq χ hχ w σ v (fun i => ha.trans_le (hσ i))).norm
  obtain ⟨hi,h⟩ := hweight (fun t => ‖SignedHDual.nonprincipal χ w (verticalSlice σ v t)‖) hc
    (fun t => norm_nonneg _) (C*(q : ℝ)^(3/2+ε)*(1+V)^(1+ε)) (by positivity) (by
      intro T hT
      apply (hbound q hq χ hχ w T hT σ v hσ).trans
      have hp : (T+V)^(1+ε) ≤ (T*(1+V))^(1+ε) := by
        apply Real.rpow_le_rpow (by positivity) (by nlinarith) (by linarith)
      calc
        _ ≤ (C*(q : ℝ)^(3/2+ε))*(T*(1+V))^(1+ε) := mul_le_mul_of_nonneg_left hp (by positivity)
        _ = _ := by rw [Real.mul_rpow (by positivity) (by positivity)]; ring) R hR
  refine ⟨hi,?_⟩
  dsimp only [V] at h
  rw [show (1 : ℝ)+ε-1/2 = 1/2+ε by ring] at h
  convert h using 1; ring

/-- A measurable amplitude controlled by the true scaled envelope is fully integrable
against the genuine dual slice, with no imposed spectral support. -/
theorem integral_norm_le {q : ℕ} [NeZero q] (hq : q.IsCubeFree')
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (w : (ZMod q)ˣ)
    (σ v : Fin 4 → ℝ) (hσ : ∀ i, 1/2 < σ i) {R B D : ℝ} (hB : 0 ≤ B)
    (hi : Integrable (fun t : ℝ => (‖SignedHDual.nonprincipal χ w (verticalSlice σ v t)‖/(1+|t|)^(1/2 : ℝ))/(1+|t|/R)^4))
    (hb : (∫ t : ℝ, (‖SignedHDual.nonprincipal χ w (verticalSlice σ v t)‖/(1+|t|)^(1/2 : ℝ))/(1+|t|/R)^4) ≤ D)
    {g : ℝ → ℂ} (hg : AEStronglyMeasurable g)
    (hgb : ∀ t : ℝ, ‖g t‖ ≤ (B/(1+|t|)^(1/2 : ℝ))/(1+|t|/R)^4) :
    Integrable (fun t => g t*SignedHDual.nonprincipal χ w (verticalSlice σ v t)) ∧
    (∫ t : ℝ, ‖g t*SignedHDual.nonprincipal χ w (verticalSlice σ v t)‖) ≤ B*D := by
  have hm := hg.mul (WeightedDualSlice.continuous_slice hq χ hχ w σ v hσ).aestronglyMeasurable
  have hp (t : ℝ) : ‖g t*SignedHDual.nonprincipal χ w (verticalSlice σ v t)‖ ≤
      B*((‖SignedHDual.nonprincipal χ w (verticalSlice σ v t)‖/(1+|t|)^(1/2 : ℝ))/(1+|t|/R)^4) := by
    rw [norm_mul]
    calc
      _ ≤ ((B/(1+|t|)^(1/2 : ℝ))/(1+|t|/R)^4)*‖SignedHDual.nonprincipal χ w (verticalSlice σ v t)‖ :=
        mul_le_mul_of_nonneg_right (hgb t) (norm_nonneg _)
      _ = _ := by ring
  have hgi := (hi.const_mul B).mono' hm (Filter.Eventually.of_forall hp)
  refine ⟨hgi,?_⟩
  calc
    _ ≤ ∫ t : ℝ, B*((‖SignedHDual.nonprincipal χ w (verticalSlice σ v t)‖/(1+|t|)^(1/2 : ℝ))/(1+|t|/R)^4) :=
      integral_mono hgi.norm (hi.const_mul B) hp
    _ = B*(∫ t : ℝ, (‖SignedHDual.nonprincipal χ w (verticalSlice σ v t)‖/(1+|t|)^(1/2 : ℝ))/(1+|t|/R)^4) := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hb hB

/-- A measurable amplitude controlled by the true scaled envelope is fully integrable
against the genuine dual slice, with no imposed spectral support. -/
theorem integral_le {q : ℕ} [NeZero q] (hq : q.IsCubeFree')
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (w : (ZMod q)ˣ)
    (σ v : Fin 4 → ℝ) (hσ : ∀ i, 1/2 < σ i) {R B D : ℝ} (hB : 0 ≤ B)
    (hi : Integrable (fun t : ℝ => (‖SignedHDual.nonprincipal χ w (verticalSlice σ v t)‖/(1+|t|)^(1/2 : ℝ))/(1+|t|/R)^4))
    (hb : (∫ t : ℝ, (‖SignedHDual.nonprincipal χ w (verticalSlice σ v t)‖/(1+|t|)^(1/2 : ℝ))/(1+|t|/R)^4) ≤ D)
    {g : ℝ → ℂ} (hg : AEStronglyMeasurable g)
    (hgb : ∀ t : ℝ, ‖g t‖ ≤ (B/(1+|t|)^(1/2 : ℝ))/(1+|t|/R)^4) :
    Integrable (fun t => g t*SignedHDual.nonprincipal χ w (verticalSlice σ v t)) ∧
    ‖∫ t : ℝ, g t*SignedHDual.nonprincipal χ w (verticalSlice σ v t)‖ ≤ B*D := by
  obtain ⟨hgi,hbnd⟩ := integral_norm_le hq χ hχ w σ v hσ hB hi hb hg hgb
  exact ⟨hgi,(norm_integral_le_integral_norm _).trans hbnd⟩

end DirichletWeylBound.EnvelopedDualSlice
