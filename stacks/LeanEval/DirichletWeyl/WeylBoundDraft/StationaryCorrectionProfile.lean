module

public import LeanEval.DirichletWeyl.WeylBoundDraft.StationaryCorrectionAmplitude
public import LeanEval.DirichletWeyl.WeylBoundDraft.FourierProfileGeometry
public import LeanEval.DirichletWeyl.WeylBoundDraft.DyadicFourierCutoff

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real MeasureTheory Set
open scoped ContDiff
namespace DirichletWeylBound.StationaryCorrectionProfile
open RescaledFourierProfile

def centerBox : Set (Fin 3 → ℝ) := Icc (fun _ => 1/4) (fun _ => 4)
def parameters (b : Fin 3 → ℝ) (z : FourSpace) : Fin 3 → ℝ := fun i => b i*z i.castSucc

def window (J : ℕ) (z : FourSpace) : ℂ := (DyadicFourierCutoff.window z : ℂ)*(z 3 : ℂ)^(2+J)

lemma contDiff_window (J : ℕ) : ContDiff ℝ ∞ (window J) :=
  (Complex.ofRealCLM.contDiff.comp DyadicFourierCutoff.contDiff_window).mul
    ((Complex.ofRealCLM.contDiff.comp (ProductMellin.contDiff_coordinate 3)).pow (2+J))

lemma contDiff_joint_parameters : ContDiff ℝ ∞ (fun p : FourSpace × (Fin 3 → ℝ) => parameters p.2 p.1) := by
  apply contDiff_pi.mpr
  intro i
  exact ((contDiff_apply ℝ (fun _ => ℝ) i).comp contDiff_snd).mul
    ((ProductMellin.contDiff_coordinate i.castSucc).comp contDiff_fst)

lemma contDiff_parameters (b : Fin 3 → ℝ) : ContDiff ℝ ∞ (parameters b) :=
  contDiff_joint_parameters.comp (contDiff_id.prodMk contDiff_const)

lemma parameters_mem {b : Fin 3 → ℝ} (hb : b∈centerBox) {z : FourSpace} (hz : z∈FourierProfileGeometry.box) :
    parameters b z ∈ TriplePhaseStationaryAmplitude.parameterBox := by
  have hi (i : Fin 3) : 1/8≤parameters b z i ∧ parameters b z i≤8 := by
    constructor
    · calc
        (1/8 : ℝ) = (1/4)*(1/2) := by norm_num
        _ ≤ b i*z i.castSucc := mul_le_mul (hb.1 i) (hz i.castSucc).1 (by norm_num) (by linarith [hb.1 i])
    · exact (mul_le_mul (hb.2 i) (hz i.castSucc).2 (by linarith [(hz i.castSucc).1]) (by norm_num)).trans_eq (by norm_num)
  exact ⟨fun i => (hi i).1,fun i => (hi i).2⟩

/-- The exact unit correction profile, including the true fixed cutoff and modulus power. -/
def unit {q : ℕ} (χ : DirichletCharacter ℂ q) (T Y₁ Y₂ s : ℝ) (J : ℕ) (b : Fin 3 → ℝ) (z : FourSpace) : ℂ :=
  window J z*StationaryCorrectionAmplitude.amplitude χ T Y₁ Y₂ s J (parameters b z)

lemma contDiff_unit {q : ℕ} (χ : DirichletCharacter ℂ q) {T Y₁ Y₂ : ℝ}
    (hT : 1≤T) (hY₁ : 0<Y₁) (hY₂ : 0<Y₂) (s : ℝ) (J : ℕ) (b : Fin 3 → ℝ) :
    ContDiff ℝ ∞ (unit χ T Y₁ Y₂ s J b) :=
  (contDiff_window J).mul ((StationaryCorrectionAmplitude.contDiff_amplitude χ hT hY₁ hY₂ s J).comp (contDiff_parameters b))

lemma support_unit {q : ℕ} (χ : DirichletCharacter ℂ q) (T Y₁ Y₂ s : ℝ) (J : ℕ) (b : Fin 3 → ℝ) :
    Function.support (unit χ T Y₁ Y₂ s J b) ⊆ FourierProfileGeometry.box := by
  intro z hz
  apply DyadicFourierCutoff.support_window
  intro he
  exact hz (by simp [unit,window,he])

/-- Genuine finite rescaled4D correction derivatives; all physical powers have been factored out exactly. -/
theorem exists_unit_bound (J N : ℕ) : ∃ K : ℝ, 0<K ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Y₁ Y₂ s : ℝ),
      1≤T → 0<Y₁ → 0<Y₂ → |s|≤1 → ∀ b ∈ centerBox,
      ∀ j≤N, ∀ z : FourSpace, ‖iteratedFDeriv ℝ j (unit χ T Y₁ Y₂ s J b) z‖≤K := by
  obtain ⟨A,hA,hAb⟩ := CompactJetBounds.exists_jet_bound (contDiff_window J) FourierProfileGeometry.compact_box N
  obtain ⟨D,hD,hDb⟩ := FourierProfileGeometry.exists_partial_bound contDiff_joint_parameters
    FourierProfileGeometry.compact_box (isCompact_Icc : IsCompact centerBox) N
  obtain ⟨B,hB,hBb⟩ := StationaryCorrectionAmplitude.exists_amplitude_bound J N
  let E := (N.factorial : ℝ)*B*D^N
  have hE : 0<E := by dsimp [E];positivity
  refine ⟨2^N*A*E,by positivity,?_⟩
  intro q χ T Y₁ Y₂ s hT hY₁ hY₂ hs b hb
  apply CompactJetBounds.jet_bound_global FourierProfileGeometry.compact_box.isClosed
    (support_unit χ T Y₁ Y₂ s J b) (by positivity) N
  intro j hj z hz
  have hf := StationaryCorrectionAmplitude.contDiff_amplitude χ hT hY₁ hY₂ s J
  have hc (k : ℕ) (hk : k≤N) :
      ‖iteratedFDeriv ℝ k (fun z => StationaryCorrectionAmplitude.amplitude χ T Y₁ Y₂ s J (parameters b z)) z‖≤E := by
    have h := norm_iteratedFDeriv_comp_le hf (contDiff_parameters b) (n := k) (by simp) z
      (C := B) (D := D) (fun i hi => hBb χ T Y₁ Y₂ s hT hY₁ hY₂ hs i (hi.trans hk) _ (parameters_mem hb hz))
      (fun i hi hik => (hDb i (hik.trans hk) b hb z hz).trans (by simpa using pow_le_pow_right₀ hD hi))
    exact h.trans (by dsimp [E];gcongr)
  have h := FourierProfileCalculus.mul_jet_bound (contDiff_window J) (hf.comp (contDiff_parameters b))
    (A := A) (by linarith) hE.le (S := 1) zero_le_one j z
    (fun i hi => by simpa using hAb i (hi.trans hj) z hz)
    (fun i hi => by simpa only [Function.comp_def,one_pow,mul_one] using hc i (hi.trans hj))
  simp only [one_pow,mul_one] at h
  exact h.trans (by gcongr;norm_num)

end DirichletWeylBound.StationaryCorrectionProfile
