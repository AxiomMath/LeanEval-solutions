module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CoshSpatialUnit
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactJetBounds

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real MeasureTheory Set Filter
open scoped ContDiff
namespace DirichletWeylBound.CoshBareSpatial
open CoupledPoissonWeight RescaledMinusJets

/-- The smooth reciprocal of the fixed square-root normalization. -/
def undo (u : Space) : ℂ := ((Real.sqrt (2*Real.pi/bessel u))⁻¹ : ℝ)

def unit {q : ℕ} (χ : DirichletCharacter ℂ q) (T Y₁ Y₂ : ℝ) (u : Space) : ℂ :=
  undo u*CoshSpatialUnit.unit χ T Y₁ Y₂ u

lemma contDiff_undo : ContDiff ℝ ∞ undo := by
  have hb (u : Space) : 0<bessel u := zero_lt_one.trans_le (bessel_lower u)
  have hp (u : Space) : 0<2*Real.pi/bessel u := div_pos (by positivity) (hb u)
  exact Complex.ofRealCLM.contDiff.comp
    (((contDiff_const.div contDiff_bessel (fun u => (hb u).ne')).sqrt
      (fun u => (hp u).ne')).inv (fun u => (Real.sqrt_pos.mpr (hp u)).ne'))

lemma unit_eq_amplitude {q : ℕ} (χ : DirichletCharacter ℂ q) (T Y₁ Y₂ : ℝ) (u : Space) :
    unit χ T Y₁ Y₂ u=(DyadicRescale.profile u : ℂ)*
      PlusCoshAmplitude.amplitude χ T (Y₁*u 0) (Y₂*(u 1*u 2)) 0 := by
  rw [unit,CoshSpatialUnit.unit_eq_amplitude]
  have hp : Real.sqrt (2*Real.pi/bessel u)≠0 :=
    (Real.sqrt_pos.mpr (div_pos (by positivity) (zero_lt_one.trans_le (bessel_lower u)))).ne'
  have hp' : (Real.sqrt (2*Real.pi/bessel u) : ℂ)≠0 := by exact_mod_cast hp
  by_cases hu : DyadicRescale.profile u=0
  · simp [CoshSpatialUnit.multiplier,hu]
  · simp only [undo,CoshSpatialUnit.multiplier,Complex.ofReal_inv,first,second,coord_eq hu]
    field_simp

lemma support_unit {q : ℕ} (χ : DirichletCharacter ℂ q) (T Y₁ Y₂ : ℝ) :
    Function.support (unit χ T Y₁ Y₂) ⊆ tsupport DyadicRescale.profile := by
  intro u hu
  apply subset_closure
  intro hz
  exact hu (by rw [unit_eq_amplitude,hz,Complex.ofReal_zero,zero_mul])

lemma contDiff_unit {q : ℕ} (χ : DirichletCharacter ℂ q) {T Y₁ Y₂ : ℝ}
    (hT : 1≤T) (hY₁ : 0<Y₁) (hY₂ : 0<Y₂) : ContDiff ℝ ∞ (unit χ T Y₁ Y₂) :=
  contDiff_undo.mul (CoshSpatialUnit.contDiff_unit χ hT hY₁ hY₂)

/-- Actual bare spatial amplitude jets, uniform in all positive GL2 dilations and spectral scales. -/
theorem exists_unit_bound (N : ℕ) : ∃ B : ℝ, 0<B ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Y₁ Y₂ : ℝ), 1≤T → 0<Y₁ → 0<Y₂ →
      ∀ j≤N, ∀ u : Space, ‖iteratedFDeriv ℝ j (unit χ T Y₁ Y₂) u‖≤B := by
  obtain ⟨D,hD,hDb⟩ := CompactJetBounds.exists_jet_bound contDiff_undo DyadicRescale.compact_profile N
  obtain ⟨B,hB,hBb⟩ := CoshSpatialUnit.exists_unit_bound N
  refine ⟨2^N*D*B,by positivity,?_⟩
  intro q χ T Y₁ Y₂ hT hY₁ hY₂
  apply CompactJetBounds.jet_bound_global isClosed_closure (support_unit χ T Y₁ Y₂) (by positivity) N
  intro j hj u hu
  have h := mul_jet_bound contDiff_undo (CoshSpatialUnit.contDiff_unit χ hT hY₁ hY₂) j u
    (by linarith) hB.le (p := 1) (e := 1) le_rfl zero_le_one
    (fun i hi => hDb i (hi.trans hj) u hu)
    (fun i hi => by simpa using hBb χ T Y₁ Y₂ hT hY₁ hY₂ i (hi.trans hj) u)
  simp only [one_pow,mul_one] at h
  exact h.trans (by gcongr;norm_num)

end DirichletWeylBound.CoshBareSpatial
