module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactScalarMellin
public import LeanEval.DirichletWeyl.WeylBoundDraft.OneDimensionalMellin

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CompactScalarMellinDecay
open Complex Real MeasureTheory Set OneDimensionalMellin
open scoped ContDiff

lemma lift_mellin (f : ℝ → ℂ) (s : ℂ) :
    ProductMellin.mellin (lift f) (fun _ => s) = mellin f s := by
  rw [ProductMellin.mellin,
    ← measurePreserving_equivalence.setIntegral_preimage_emb equivalence.measurableEmbedding]
  have he : equivalence ⁻¹' (ProductMellin.positive (d := 1)) = Ioi (0 : ℝ) := by
    ext y
    simp [equivalence_apply, point, ProductMellin.positive]
  rw [he]
  simp [equivalence_apply, OneDimensionalMellin.lift, point, mellin, smul_eq_mul]

lemma vertical_eq (f : ℝ → ℂ) (σ t : ℝ) :
    ProductMellin.verticalSpectrum (lift f) (fun _ => σ) (point t) = mellin f ((σ : ℂ) + I * t) := by
  unfold ProductMellin.verticalSpectrum
  rw [show ProductMellin.verticalLine (fun _ : Fin 1 => σ) (point t) =
      fun _ : Fin 1 => (σ : ℂ) + I * t by
        funext i; simp [ProductMellin.verticalLine, point, mul_comm]]
  exact lift_mellin f _

lemma integrable_vertical {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) {a b : ℝ} (ha : 0 < a)
    (hs : Function.support f ⊆ Icc a b) (σ : ℝ) :
    Integrable (fun t : ℝ => mellin f ((σ : ℂ) + I * t)) := by
  have hi := measurePreserving_equivalence.integrable_comp_of_integrable
    (ProductMellin.integrable_verticalSpectrum (contDiff_lift hf) (fun _ => ha) (support_lift hs) (fun _ => σ))
  simpa only [Function.comp_def, equivalence_apply, vertical_eq] using hi

/-- A genuine compact smooth Mellin transform decays rapidly, uniformly on each real strip. -/
lemma uniform_decay {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) {a b : ℝ} (ha : 0 < a)
    (hs : Function.support f ⊆ Icc a b) (u v : ℝ) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ ∈ Icc u v, ∀ t : ℝ,
      ‖mellin f ((σ : ℂ) + I * t)‖ ≤ C / (1 + |t|) ^ N := by
  let K : Set (Fin 1 → ℝ) := (fun σ : ℝ => fun _ : Fin 1 => σ) '' Icc u v
  have hK : IsCompact K := isCompact_Icc.image (by fun_prop)
  obtain ⟨C, hC, hc⟩ := UniformMellinDecay.uniform_coordinate_majorant
    (contDiff_lift hf) (fun _ => ha) (support_lift hs) hK 0 N
  refine ⟨C, hC, ?_⟩
  intro σ hσ t
  have h := hc (fun _ => σ) ⟨σ, hσ, rfl⟩ (point t) (0 : Fin 1)
  simp only [pow_zero, one_mul] at h
  rw [vertical_eq] at h
  simpa only [point, PiLp.toLp_apply] using h

/-- Actual scalar inversion in the convention used for Eisenstein synthesis. -/
lemma inversion {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) {a b : ℝ} (ha : 0 < a)
    (hs : Function.support f ⊆ Icc a b) (c : ℝ) {y : ℝ} (hy : 0 < y) :
    f y = (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ,
      (y : ℂ) ^ ((c : ℂ) + I * t) * mellin f (-((c : ℂ) + I * t)) := by
  have hiv : Complex.VerticalIntegrable (mellin f) (-c) := by
    simpa only [Complex.VerticalIntegrable, mul_comm I] using integrable_vertical hf ha hs (-c)
  have h := mellinInv_mellin_eq (-c) f hy (CompactScalarMellin.convergent hf.continuous ha hs _) hiv
    hf.continuous.continuousAt
  rw [← h, mellinInv]
  have he : (∫ t : ℝ, (y : ℂ) ^ (-((-c : ℝ) + (t : ℂ) * I)) •
      mellin f ((-c : ℝ) + (t : ℂ) * I)) =
      ∫ t : ℝ, (y : ℂ) ^ ((c : ℂ) + I * t) * mellin f (-((c : ℂ) + I * t)) := by
    rw [← integral_neg_eq_self]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun t => by
      have h1 : -(((-c : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I) = (c : ℂ) + I * t := by push_cast; ring
      have h2 : (((-c : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I) = -((c : ℂ) + I * t) := by push_cast; ring
      dsimp only
      rw [h1, h2, smul_eq_mul])
  rw [he, Complex.real_smul]
  push_cast
  ring

end DirichletWeylBound.CompactScalarMellinDecay
