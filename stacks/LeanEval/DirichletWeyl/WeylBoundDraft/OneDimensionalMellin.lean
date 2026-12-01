module

public import LeanEval.DirichletWeyl.WeylBoundDraft.UniformMellinDecay
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.MellinTransform

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OneDimensionalMellin
open Complex Real MeasureTheory Set ProductMellin
open scoped ContDiff

def point (t : ℝ) : Space 1 := WithLp.toLp 2 (fun _ => t)

def lift (f : ℝ → ℂ) (x : Space 1) : ℂ := f (x 0)

def equivalence : ℝ ≃ᵐ Space 1 :=
  (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))

lemma equivalence_apply (t : ℝ) : equivalence t = point t := rfl

lemma measurePreserving_equivalence : MeasurePreserving equivalence :=
  (PiLp.volume_preserving_toLp (Fin 1)).comp ((volume_preserving_funUnique (Fin 1) ℝ).symm _)

lemma integral_point {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Space 1 → E) : (∫ x : Space 1, F x) = ∫ t : ℝ, F (point t) :=
  (measurePreserving_equivalence.integral_comp' F).symm

lemma contDiff_lift {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (lift f) :=
  hf.comp (contDiff_coordinate 0)

lemma support_lift {f : ℝ → ℂ} {a b : ℝ} (hs : Function.support f ⊆ Icc a b) :
    Function.support (lift f) ⊆ box (fun _ => a) (fun _ => b) := by
  intro x hx i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  exact hs hx

/-- The literal one-dimensional product Mellin coefficient on the zero real-part line. -/
def spectrum (f : ℝ → ℂ) (t : ℝ) : ℂ := verticalSpectrum (lift f) (fun _ => 0) (point t)

/-- Exact compatibility with Mathlib's scalar positive-half-line Mellin transform. -/
lemma spectrum_eq_scalar (f : ℝ → ℂ) (t : ℝ) : spectrum f t = _root_.mellin f ((t:ℂ)*I) := by
  rw [spectrum,verticalSpectrum,ProductMellin.mellin,
    ← measurePreserving_equivalence.setIntegral_preimage_emb equivalence.measurableEmbedding]
  have he : equivalence ⁻¹' (positive (d := 1)) = Ioi (0:ℝ) := by
    ext y
    simp [equivalence_apply,point,positive]
  rw [he]
  simp [equivalence_apply,lift,point,verticalLine,_root_.mellin,smul_eq_mul]

lemma integrable_spectrum {f : ℝ → ℂ} {a b : ℝ} (hf : ContDiff ℝ ∞ f) (ha : 0 < a)
    (hs : Function.support f ⊆ Icc a b) : Integrable (spectrum f) :=
  measurePreserving_equivalence.integrable_comp_of_integrable
    (integrable_verticalSpectrum (contDiff_lift hf) (fun _ => ha) (support_lift hs) _)

/-- Exact scalar inversion inherited from the true dimension-one Lebesgue Mellin inversion. -/
theorem inversion {f : ℝ → ℂ} {a b : ℝ} (hf : ContDiff ℝ ∞ f) (ha : 0 < a)
    (hs : Function.support f ⊆ Icc a b) {y : ℝ} (hy : 0 < y) :
    f y = (2*π : ℂ)⁻¹ * ∫ t : ℝ, Complex.exp (-(t*Real.log y : ℝ)*I)*spectrum f t := by
  have h := ProductMellin.inversion_integral (contDiff_lift hf) (fun _ => ha)
    (support_lift hs) (fun _ => 0) (x := point y) (fun _ => hy)
  rw [integral_point] at h
  simpa [lift,point,inverseWeight,inversePhase,spectrum] using h

lemma norm_point (t : ℝ) : ‖point t‖ = |t| := by
  simp [point,EuclideanSpace.norm_eq,Real.sqrt_sq_eq_abs]

lemma integrable_weighted_spectrum {f : ℝ → ℂ} {a b : ℝ} (hf : ContDiff ℝ ∞ f) (ha : 0 < a)
    (hs : Function.support f ⊆ Icc a b) (N : ℕ) :
    Integrable (fun t : ℝ => (1+|t|)^N*‖spectrum f t‖) := by
  obtain ⟨B,hB,hint⟩ := UniformMellinDecay.uniform_weighted_integral
    (contDiff_lift hf) (fun _ => ha) (support_lift hs) (isCompact_singleton (x := fun _ : Fin 1 => (0:ℝ))) N
  have hi := (hint _ (mem_singleton _)).1
  have h := measurePreserving_equivalence.integrable_comp_of_integrable hi
  simpa only [Function.comp_def,equivalence_apply,norm_point,spectrum] using h

end DirichletWeylBound.OneDimensionalMellin
