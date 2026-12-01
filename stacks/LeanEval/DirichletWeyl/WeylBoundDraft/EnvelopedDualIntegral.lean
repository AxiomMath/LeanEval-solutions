module

public import LeanEval.DirichletWeyl.WeylBoundDraft.EnvelopedDualSlice
public import LeanEval.DirichletWeyl.WeylBoundDraft.ProductMellin

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.EnvelopedDualIntegral
open Complex Real MeasureTheory Set ProductMellin DualLProduct

/-- All four free Mellin offsets have degree at most two in the Euclidean norm. -/
theorem offset_bound {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (u : Space 4) :
    (1+∑ i : Fin 4, |u i|)^(1+ε) ≤ 25*(1+‖u‖)^2 := by
  have hsum : (∑ i : Fin 4, |u i|) ≤ 4*‖u‖ := by
    calc
      _ ≤ ∑ _i : Fin 4, ‖u‖ := Finset.sum_le_sum (fun i _ => by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le u i)
      _ = _ := by simp
  calc
    _ ≤ (5*(1+‖u‖))^(1+ε) := by gcongr; linarith [norm_nonneg u]
    _ ≤ (5*(1+‖u‖))^(2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by nlinarith [norm_nonneg u]) (by linarith)
    _ = _ := by rw [Real.rpow_two,mul_pow]; norm_num

/-- Actual joint continuity of the signed H function on the five-variable slice. -/
theorem continuous_joint {q : ℕ} [NeZero q] (hq : q.IsCubeFree')
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (w : (ZMod q)ˣ)
    (σ : Fin 4 → ℝ) (hσ : ∀ i, 1/2 < σ i) :
    Continuous (fun p : Space 4 × ℝ => SignedHDual.nonprincipal χ w
      (verticalSlice σ (fun i => p.1 i) p.2)) := by
  have hv : Continuous (fun p : Space 4 × ℝ => verticalSlice σ (fun i => p.1 i) p.2) := by
    unfold verticalSlice
    fun_prop
  apply continuous_iff_continuousAt.mpr
  intro p
  have hs : ∀ i, 1/2 < (verticalSlice σ (fun i => p.1 i) p.2 i).re := by
    intro i
    fin_cases i <;> simpa [verticalSlice] using hσ _
  exact (SignedHDual.differentiableAt_nonprincipal hq χ hχ w _ hs).continuousAt.comp (f := fun p : Space 4 × ℝ => verticalSlice σ (fun i => p.1 i) p.2) hv.continuousAt

/-- Genuine five-dimensional absolute integrability and the quantitative separated
Mellin bound, from the actual phase envelope and a weighted profile L1 norm. -/
theorem exists_bound {A : ℝ} (hA : 2 ≤ A) (hprime : PrimeFieldCharacterSumBound A)
    (r ε : ℝ) (hr : 1/2 < r) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q], q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ (w : (ZMod q)ˣ)
      (σ : Fin 4 → ℝ), (∀ i, r ≤ σ i) → ∀ (W : Space 4 → ℂ) (g : ℝ → ℂ),
      AEStronglyMeasurable W → AEStronglyMeasurable g → ∀ B M R : ℝ, 0 ≤ B → 0 ≤ M → 1 ≤ R →
      Integrable (fun u : Space 4 => (1+‖u‖)^2*‖W u‖) →
      (∫ u : Space 4, (1+‖u‖)^2*‖W u‖) ≤ B →
      (∀ t : ℝ, ‖g t‖ ≤ (M/(1+|t|)^(1/2 : ℝ))/(1+|t|/R)^4) →
      Integrable (fun p : Space 4 × ℝ => W p.1*(g p.2*
        SignedHDual.nonprincipal χ w (verticalSlice σ (fun i => p.1 i) p.2))) (volume.prod volume) ∧
      ‖∫ u : Space 4, W u*(∫ t : ℝ, g t*
        SignedHDual.nonprincipal χ w (verticalSlice σ (fun i => u i) t))‖ ≤
        C*M*B*(q : ℝ)^(3/2+ε)*R^(1/2+ε) := by
  obtain ⟨D,hD,hdual⟩ := EnvelopedDualSlice.exists_envelope_bound hA hprime r ε hr hε hε1
  refine ⟨25*D,by positivity,?_⟩
  intro q _ hq χ hχ w σ hσ W g hW hg B M R hB hM hR hw hwB hgb
  let F : Space 4 × ℝ → ℂ := fun p => W p.1*(g p.2*
    SignedHDual.nonprincipal χ w (verticalSlice σ (fun i => p.1 i) p.2))
  let V : ℝ := 25*D*M*(q : ℝ)^(3/2+ε)*R^(1/2+ε)
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hslice (u : Space 4) : Integrable (fun t => F (u,t)) ∧
      (∫ t : ℝ, ‖F (u,t)‖) ≤ V*((1+‖u‖)^2*‖W u‖) := by
    obtain ⟨hi,hb⟩ := hdual q hq χ hχ w σ (fun i => u i) hσ R hR
    obtain ⟨hgi,hgB⟩ := EnvelopedDualSlice.integral_norm_le hq χ hχ w σ (fun i => u i)
      (fun i => hr.trans_le (hσ i)) hM hi hb hg hgb
    refine ⟨hgi.const_mul (W u),?_⟩
    change (∫ t : ℝ, ‖W u * (g t * SignedHDual.nonprincipal χ w (verticalSlice σ (fun i => u i) t))‖) ≤ _
    simp_rw [norm_mul (W u)]
    rw [integral_const_mul]
    calc
      _ ≤ ‖W u‖*(M*(D*(q : ℝ)^(3/2+ε)*(1+∑ i : Fin 4, |u i|)^(1+ε)*R^(1/2+ε))) :=
        mul_le_mul_of_nonneg_left hgB (norm_nonneg _)
      _ ≤ ‖W u‖*(M*(D*(q : ℝ)^(3/2+ε)*(25*(1+‖u‖)^2)*R^(1/2+ε))) := by
        gcongr
        exact offset_bound hε.le hε1 u
      _ = V*((1+‖u‖)^2*‖W u‖) := by dsimp [V]; ring
  have hm : AEStronglyMeasurable F (volume.prod volume) :=
    hW.comp_fst.mul (hg.comp_snd.mul (continuous_joint hq χ hχ w σ
      (fun i => hr.trans_le (hσ i))).aestronglyMeasurable)
  have hnorm : Integrable (fun u : Space 4 => ∫ t : ℝ, ‖F (u,t)‖) := by
    apply (hw.const_mul V).mono' hm.norm.integral_prod_right'
    filter_upwards [] with u
    rw [Real.norm_of_nonneg (integral_nonneg (fun t => norm_nonneg _))]
    exact (hslice u).2
  have hFi : Integrable F (volume.prod volume) :=
    (integrable_prod_iff hm).mpr ⟨Filter.Eventually.of_forall (fun u => (hslice u).1),hnorm⟩
  refine ⟨hFi,?_⟩
  have hp (u : Space 4) : ‖W u*(∫ t : ℝ, g t*
      SignedHDual.nonprincipal χ w (verticalSlice σ (fun i => u i) t))‖ ≤ V*((1+‖u‖)^2*‖W u‖) := by
    rw [← integral_const_mul]
    exact (norm_integral_le_integral_norm _).trans (hslice u).2
  calc
    _ ≤ ∫ u : Space 4, V*((1+‖u‖)^2*‖W u‖) :=
      norm_integral_le_of_norm_le (hw.const_mul V) (Filter.Eventually.of_forall hp)
    _ = V*(∫ u : Space 4, (1+‖u‖)^2*‖W u‖) := integral_const_mul _ _
    _ ≤ V*B := mul_le_mul_of_nonneg_left hwB hV
    _ = _ := by dsimp [V]; ring

end DirichletWeylBound.EnvelopedDualIntegral
