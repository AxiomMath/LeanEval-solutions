module

public import LeanEval.DirichletWeyl.WeylBoundDraft.StationaryParameterGeometry
public import LeanEval.DirichletWeyl.WeylBoundDraft.DyadicFourierCutoff

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real MeasureTheory Set Filter
open scoped ContDiff
namespace DirichletWeylBound.StationaryLeadingProfile
open CoupledPoissonWeight RescaledFourierProfile StationaryParameterGeometry

/-- The actual fixed four-dimensional dyadic window including the exact rescaled c squared. -/
def window (z : FourSpace) : ℂ := (DyadicFourierCutoff.window z : ℂ)*(z 3 : ℂ)^2

lemma contDiff_window : ContDiff ℝ ∞ window :=
  (Complex.ofRealCLM.contDiff.comp DyadicFourierCutoff.contDiff_window).mul
    ((Complex.ofRealCLM.contDiff.comp (ProductMellin.contDiff_coordinate 3)).pow 2)

lemma support_window : Function.support window ⊆ FourierProfileGeometry.box := by
  intro z hz
  apply DyadicFourierCutoff.support_window
  intro he
  exact hz (by simp [window,he])

/-- The normalized bare leading profile depends on genuine external frequency and modulus coordinates. -/
def unit {q : ℕ} (χ : DirichletCharacter ℂ q) (T Y₁ Y₂ : ℝ) (a : Fin 3 → ℝ) (z : FourSpace) : ℂ :=
  window z*CoshBareSpatial.unit χ T Y₁ Y₂ (critical a z)

lemma contDiff_unit {q : ℕ} (χ : DirichletCharacter ℂ q) {T Y₁ Y₂ : ℝ}
    (hT : 1≤T) (hY₁ : 0<Y₁) (hY₂ : 0<Y₂) (a : Fin 3 → ℝ) :
    ContDiff ℝ ∞ (unit χ T Y₁ Y₂ a) :=
  contDiff_window.mul ((CoshBareSpatial.contDiff_unit χ hT hY₁ hY₂).comp (contDiff_critical a))

lemma support_unit {q : ℕ} (χ : DirichletCharacter ℂ q) (T Y₁ Y₂ : ℝ) (a : Fin 3 → ℝ) :
    Function.support (unit χ T Y₁ Y₂ a) ⊆ FourierProfileGeometry.box := by
  intro z hz
  apply support_window
  intro he
  exact hz (by simp [unit,he])

/-- Every finite number of actual rescaled external-parameter derivatives is uniformly bounded. -/
theorem exists_unit_bound (N : ℕ) : ∃ K : ℝ, 0<K ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Y₁ Y₂ : ℝ), 1≤T → 0<Y₁ → 0<Y₂ →
      ∀ a ∈ parameterBox, ∀ j≤N, ∀ z : FourSpace,
      ‖iteratedFDeriv ℝ j (unit χ T Y₁ Y₂ a) z‖≤K := by
  obtain ⟨D,hD,hDb⟩ := CompactJetBounds.exists_jet_bound contDiff_window FourierProfileGeometry.compact_box N
  obtain ⟨B,hB,hBb⟩ := CoshBareSpatial.exists_unit_bound N
  obtain ⟨E,hE,hEb⟩ := exists_comp_bound N
  refine ⟨2^N*D*(E*B),by positivity,?_⟩
  intro q χ T Y₁ Y₂ hT hY₁ hY₂ a ha
  apply CompactJetBounds.jet_bound_global FourierProfileGeometry.compact_box.isClosed
    (support_unit χ T Y₁ Y₂ a) (by positivity) N
  intro j hj z hz
  have hf := CoshBareSpatial.contDiff_unit χ hT hY₁ hY₂
  have h := FourierProfileCalculus.mul_jet_bound contDiff_window (hf.comp (contDiff_critical a))
    (A := D) (by linarith) (by positivity : 0≤E*B) (S := 1) zero_le_one j z
    (fun i hi => by simpa using hDb i (hi.trans hj) z hz)
    (fun i hi => by simpa only [Function.comp_def,one_pow,mul_one] using hEb _ hf B hB.le (hBb χ T Y₁ Y₂ hT hY₁ hY₂) a ha i (hi.trans hj) z hz)
  simp only [one_pow,mul_one] at h
  exact h.trans (by gcongr;norm_num)

end DirichletWeylBound.StationaryLeadingProfile
