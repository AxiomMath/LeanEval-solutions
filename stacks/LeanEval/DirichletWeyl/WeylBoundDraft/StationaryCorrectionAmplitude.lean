module

public import LeanEval.DirichletWeyl.WeylBoundDraft.StationaryCorrectionOperator
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactJetBounds
public import LeanEval.DirichletWeyl.WeylBoundDraft.FourierProfileCalculus
public import LeanEval.DirichletWeyl.WeylBoundDraft.CoshSpatialUnit

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real MeasureTheory Set
open scoped ContDiff
namespace DirichletWeylBound.StationaryCorrectionAmplitude
open TriplePhaseGeometry TriplePhaseStationaryAmplitude StationaryCorrectionOperator

/-- True mixed parameter/spatial derivatives of the actual Jacobian amplitude on any fixed compact set. -/
theorem exists_joint_bound {K : Set Config} (hK : IsCompact K) (L : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ (f : Vector → ℂ), ContDiff ℝ ∞ f → ∀ B : ℝ, 0≤B →
      (∀ j≤L, ∀ u, ‖iteratedFDeriv ℝ j f u‖≤B) →
      ∀ j≤L, ∀ p ∈ K, ‖iteratedFDeriv ℝ j (joint f) p‖≤C*B := by
  obtain ⟨D,hD,hDb⟩ := CompactJetBounds.exists_jet_bound contDiff_smoothInverse hK L
  obtain ⟨A,hA,hAb⟩ := CompactJetBounds.exists_jet_bound contDiff_multiplier hK L
  refine ⟨2^L*A*((L.factorial : ℝ)*D^L),by positivity,?_⟩
  intro f hf B hB hb j hj p hp
  have hcomp (k : ℕ) (hk : k≤L) : ‖iteratedFDeriv ℝ k (f ∘ smoothInverse) p‖≤((L.factorial : ℝ)*D^L)*B := by
    have h := norm_iteratedFDeriv_comp_le hf contDiff_smoothInverse (n := k) (by simp) p
      (C := B) (D := D) (fun i hi => hb i (hi.trans hk) _)
      (fun i hi hik => (hDb i (hik.trans hk) p hp).trans (by simpa using pow_le_pow_right₀ hD hi))
    apply h.trans
    calc
      _ = ((k.factorial : ℝ)*D^k)*B := by ring
      _ ≤ _ := by gcongr
  have h := FourierProfileCalculus.mul_jet_bound contDiff_multiplier (hf.comp contDiff_smoothInverse)
    (A := A) (by linarith) (B := ((L.factorial : ℝ)*D^L)*B) (by positivity) (S := 1) zero_le_one j p
    (fun i hi => by simpa using hAb i (hi.trans hj) p hp)
    (fun i hi => by simpa only [Function.comp_def,one_pow,mul_one] using hcomp i (hi.trans hj))
  simp only [one_pow,mul_one] at h
  apply h.trans
  calc
    _ = (2^j*A*((L.factorial : ℝ)*D^L))*B := by ring
    _ ≤ _ := by gcongr;norm_num

/-- Genuine derivatives of each signed quadratic coefficient with respect to its moving frequency parameters. -/
theorem exists_raw_bound (J N : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ (f : Vector → ℂ), ContDiff ℝ ∞ f → ∀ B : ℝ, 0≤B →
      (∀ j≤N+2*J, ∀ u, ‖iteratedFDeriv ℝ j f u‖≤B) →
      ∀ s : ℝ, |s|≤1 → ∀ j≤N, ∀ a ∈ parameterBox,
      ‖iteratedFDeriv ℝ j (raw s J f) a‖≤C*B := by
  have hK : IsCompact (parameterBox ×ˢ ({0} : Set Vector)) := isCompact_Icc.prod (isCompact_singleton)
  obtain ⟨C,hC,hCb⟩ := exists_joint_bound hK (N+2*J)
  have hinj : ContDiff ℝ ∞ (fun a : Param => (a,(0 : Vector))) := contDiff_id.prodMk contDiff_const
  obtain ⟨D,hD,hDb⟩ := CompactJetBounds.exists_jet_bound hinj (isCompact_Icc : IsCompact parameterBox) N
  refine ⟨(N.factorial : ℝ)*(3^J*C)*D^N,by positivity,?_⟩
  intro f hf B hB hb s hs j hj a ha
  have hF := contDiff_joint hf
  have hbound (i : ℕ) (hi : i≤j) :
      ‖iteratedFDeriv ℝ i (StationaryDirectionalJets.iterate s directions J (joint f)) (a,0)‖≤(3^J*C)*B := by
    apply (StationaryDirectionalJets.norm_iterate_jet hF hs norm_directions J i (a,0)).trans
    calc
      _ ≤ 3^J*(C*B) := mul_le_mul_of_nonneg_left
        (hCb f hf B hB hb (i+2*J) (by omega) (a,0) ⟨ha,rfl⟩) (by positivity)
      _ = _ := by ring
  have h := norm_iteratedFDeriv_comp_le (StationaryDirectionalJets.contDiff_iterate hF s directions J)
    hinj (n := j) (by simp) a (C := (3^J*C)*B) (D := D) hbound
    (fun i hi hij => (hDb i (hij.trans hj) a ha).trans (by simpa using pow_le_pow_right₀ hD hi))
  apply h.trans
  calc
    _ = ((j.factorial : ℝ)*(3^J*C)*D^j)*B := by ring
    _ ≤ _ := by gcongr

/-- The actual normalized spectral amplitude, with all GL2 factors still present. -/
def amplitude {q : ℕ} (χ : DirichletCharacter ℂ q) (T Y₁ Y₂ s : ℝ) (J : ℕ) : Param → ℂ :=
  raw s J (CoshSpatialUnit.unit χ T Y₁ Y₂)

lemma contDiff_amplitude {q : ℕ} (χ : DirichletCharacter ℂ q) {T Y₁ Y₂ : ℝ}
    (hT : 1≤T) (hY₁ : 0<Y₁) (hY₂ : 0<Y₂) (s : ℝ) (J : ℕ) :
    ContDiff ℝ ∞ (amplitude χ T Y₁ Y₂ s J) :=
  contDiff_raw (CoshSpatialUnit.contDiff_unit χ hT hY₁ hY₂) s J

lemma support_unit {q : ℕ} (χ : DirichletCharacter ℂ q) (T Y₁ Y₂ : ℝ) :
    Function.support (CoshSpatialUnit.unit χ T Y₁ Y₂) ⊆ sourceBox := by
  intro u hu
  have hp : DyadicRescale.profile u≠0 := by
    intro hz
    exact hu (by rw [CoshSpatialUnit.unit_eq_amplitude];simp [CoshSpatialUnit.multiplier,hz])
  exact fun i => RescaledMinusJets.profile_support hp i

/-- Uniform actual correction jets use precisely N+2J finite true spatial derivatives. -/
theorem exists_amplitude_bound (J N : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Y₁ Y₂ s : ℝ),
      1≤T → 0<Y₁ → 0<Y₂ → |s|≤1 → ∀ j≤N, ∀ a ∈ parameterBox,
      ‖iteratedFDeriv ℝ j (amplitude χ T Y₁ Y₂ s J) a‖≤C := by
  obtain ⟨D,hD,hDb⟩ := exists_raw_bound J N
  obtain ⟨B,hB,hBb⟩ := CoshSpatialUnit.exists_unit_bound (N+2*J)
  refine ⟨D*B,mul_pos hD hB,?_⟩
  intro q χ T Y₁ Y₂ s hT hY₁ hY₂ hs j hj a ha
  exact hDb _ (CoshSpatialUnit.contDiff_unit χ hT hY₁ hY₂) B hB.le
    (hBb χ T Y₁ Y₂ hT hY₁ hY₂) s hs j hj a ha

end DirichletWeylBound.StationaryCorrectionAmplitude
