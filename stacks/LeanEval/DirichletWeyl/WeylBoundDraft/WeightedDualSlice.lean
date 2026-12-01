module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PolynomialMomentWeight
public import LeanEval.DirichletWeyl.WeylBoundDraft.SignedHDual

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.WeightedDualSlice
open Complex Real MeasureTheory DualLProduct
open scoped Topology

/-- Genuine continuity along the signed dual-series line. -/
theorem continuous_slice {q : ℕ} [NeZero q] (hq : q.IsCubeFree')
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (w : (ZMod q)ˣ)
    (σ v : Fin 4 → ℝ) (hσ : ∀ i, 1/2 < σ i) :
    Continuous (fun t : ℝ => SignedHDual.nonprincipal χ w (verticalSlice σ v t)) := by
  have hv : Continuous (verticalSlice σ v) := by unfold verticalSlice; fun_prop
  apply continuous_iff_continuousAt.mpr
  intro t
  have hs : ∀ i, 1/2 < (verticalSlice σ v t i).re := by
    intro i
    fin_cases i <;> simpa [verticalSlice] using hσ _
  exact (SignedHDual.differentiableAt_nonprincipal hq χ hχ w _ hs).continuousAt.comp hv.continuousAt

/-- The actual whole-line inverse-fourth weighted dual mean. Prime-field cancellation is
an explicit premise; every interval-to-infinite-integral step is discharged. -/
theorem exists_weighted_bound {A : ℝ} (hA : 2 ≤ A)
    (hprime : PrimeFieldCharacterSumBound A) (a ε : ℝ) (ha : 1/2 < a) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q], q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ (w : (ZMod q)ˣ)
      (σ v : Fin 4 → ℝ), (∀ i, a ≤ σ i) →
      Integrable (fun t : ℝ => ‖SignedHDual.nonprincipal χ w (verticalSlice σ v t)‖/(1+|t|)^4) ∧
      (∫ t : ℝ, ‖SignedHDual.nonprincipal χ w (verticalSlice σ v t)‖/(1+|t|)^4) ≤
        C*(q : ℝ)^(3/2+ε)*(1+∑ i : Fin 4, |v i|)^(1+ε) := by
  let δ := min ε 1
  have hδ : 0 < δ := lt_min hε (by norm_num)
  obtain ⟨C,hC,hbound⟩ := SignedHDual.exists_nonprincipal_moment_bound hA hprime a δ ha hδ
  obtain ⟨K,hK,hweight⟩ := PolynomialMomentWeight.exists_weighted_bound
  refine ⟨K*C,mul_pos hK hC,?_⟩
  intro q _ hq χ hχ w σ v hσ
  have hV : 0 ≤ ∑ i : Fin 4, |v i| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  obtain ⟨hi,hb⟩ := hweight (fun t => ‖SignedHDual.nonprincipal χ w (verticalSlice σ v t)‖)
    (continuous_slice hq χ hχ w σ v (fun i => ha.trans_le (hσ i))).norm
    (fun t => norm_nonneg _) (C*(q : ℝ)^(3/2+δ)) (∑ i : Fin 4, |v i|) (1+δ)
    (by positivity) hV (by linarith) (by dsimp [δ]; linarith [min_le_right ε 1])
    (fun T hT => hbound q hq χ hχ w T hT σ v hσ)
  refine ⟨hi,hb.trans ?_⟩
  have hq1 : 1 ≤ (q : ℝ) := by exact_mod_cast (NeZero.pos q)
  have hV1 : 1 ≤ 1+∑ i : Fin 4, |v i| := by linarith
  calc
    _ = (K*C)*(q : ℝ)^(3/2+δ)*(1+∑ i : Fin 4, |v i|)^(1+δ) := by ring
    _ ≤ _ := by
      gcongr <;> exact min_le_left ε 1

/-- A genuinely measurable amplitude dominated by the inverse-fourth weight gives a
fully integrable complex dual slice and its quantitative bound. -/
theorem weighted_integral_le {q : ℕ} [NeZero q] (hq : q.IsCubeFree')
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (w : (ZMod q)ˣ)
    (σ v : Fin 4 → ℝ) (hσ : ∀ i, 1/2 < σ i)
    (C B : ℝ) (hB : 0 ≤ B)
    (hi : Integrable (fun t : ℝ => ‖SignedHDual.nonprincipal χ w (verticalSlice σ v t)‖/(1+|t|)^4))
    (hb : (∫ t : ℝ, ‖SignedHDual.nonprincipal χ w (verticalSlice σ v t)‖/(1+|t|)^4) ≤ C)
    {g : ℝ → ℂ} (hg : AEStronglyMeasurable g)
    (hgb : ∀ t, ‖g t‖ ≤ B/(1+|t|)^4) :
    Integrable (fun t : ℝ => g t*SignedHDual.nonprincipal χ w (verticalSlice σ v t)) ∧
    ‖∫ t : ℝ, g t*SignedHDual.nonprincipal χ w (verticalSlice σ v t)‖ ≤ B*C := by
  have hm := hg.mul (continuous_slice hq χ hχ w σ v hσ).aestronglyMeasurable
  have hpoint (t : ℝ) : ‖g t*SignedHDual.nonprincipal χ w (verticalSlice σ v t)‖ ≤
      B*(‖SignedHDual.nonprincipal χ w (verticalSlice σ v t)‖/(1+|t|)^4) := by
    rw [norm_mul]
    calc
      _ ≤ (B/(1+|t|)^4)*‖SignedHDual.nonprincipal χ w (verticalSlice σ v t)‖ :=
        mul_le_mul_of_nonneg_right (hgb t) (norm_nonneg _)
      _ = _ := by ring
  have hgi := (hi.const_mul B).mono' hm (Filter.Eventually.of_forall hpoint)
  refine ⟨hgi,(norm_integral_le_integral_norm _).trans ?_⟩
  calc
    _ ≤ ∫ t : ℝ, B*(‖SignedHDual.nonprincipal χ w (verticalSlice σ v t)‖/(1+|t|)^4) :=
      integral_mono hgi.norm (hi.const_mul B) hpoint
    _ = B*(∫ t : ℝ, ‖SignedHDual.nonprincipal χ w (verticalSlice σ v t)‖/(1+|t|)^4) := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hb hB

end DirichletWeylBound.WeightedDualSlice
