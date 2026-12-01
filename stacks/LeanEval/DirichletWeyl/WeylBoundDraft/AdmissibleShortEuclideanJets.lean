module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortLocalizedJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.TriplePhaseJointJetBound

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real MeasureTheory Set
open scoped ContDiff
namespace DirichletWeylBound.AdmissibleShortEuclideanJets
open TriplePhaseStationaryGaussian TriplePhaseStationaryJets
abbrev Param := TriplePhaseParameterJets.Param 3

def parameters (p : Param) : TriplePhaseStationaryAmplitude.Param := fun i => p i

def geometry (p : Param × Vector) : TriplePhaseStationaryAmplitude.Config := (parameters p.1,p.2)

def parameterBox : Set Param := ProductMellin.box (fun _ => 1/8) (fun _ => 8)

lemma compact_parameterBox : IsCompact parameterBox := ProductMellin.isCompact_box _ _

lemma parameters_mem_iff (p : Param) :
    parameters p ∈ TriplePhaseStationaryAmplitude.parameterBox ↔ p ∈ parameterBox := by
  change ((∀ i, (1/8 : ℝ) ≤ p i) ∧ (∀ i, p i ≤ (8 : ℝ))) ↔ ∀ i, (1/8 : ℝ) ≤ p i ∧ p i ≤ (8 : ℝ)
  exact forall_and.symm

lemma contDiff_geometry : ContDiff ℝ ∞ geometry := by
  apply ContDiff.prodMk _ contDiff_snd
  apply contDiff_pi.mpr
  intro i
  exact (ProductMellin.contDiff_coordinate i).comp contDiff_fst

/-- The actual localized NEWshort transformed amplitude in Euclidean stationary parameter coordinates. -/
def amplitude {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ Y₁ Y₂ v : ℝ) (p : Param × Vector) : ℂ :=
  AdmissibleShortLocalizedJets.localized χ T Δ Y₁ Y₂ v (geometry p)

lemma contDiff_amplitude {q : ℕ} (χ : DirichletCharacter ℂ q) {T Δ Y₁ Y₂ : ℝ}
    (hΔ : 1 ≤ Δ) (hDT : Δ ≤ T) (hY₁ : 0 < Y₁) (hY₂ : 0 < Y₂) (v : ℝ) :
    ContDiff ℝ ∞ (amplitude χ T Δ Y₁ Y₂ v) :=
  (AdmissibleShortLocalizedJets.contDiff_localized χ hΔ hDT hY₁ hY₂ v).comp contDiff_geometry

lemma support_amplitude {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ Y₁ Y₂ v : ℝ) :
    Function.support (amplitude χ T Δ Y₁ Y₂ v) ⊆ parameterBox ×ˢ commonSupport := by
  intro p hp
  have h := AdmissibleShortLocalizedJets.support_localized χ T Δ Y₁ Y₂ v hp
  exact ⟨(parameters_mem_iff p.1).mp h.1,h.2⟩

lemma zero_outside {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ Y₁ Y₂ v : ℝ)
    (p : Param × Vector) (hp : p ∉ parameterBox ×ˢ commonSupport) : amplitude χ T Δ Y₁ Y₂ v p = 0 := by
  by_contra hn
  exact hp (support_amplitude χ T Δ Y₁ Y₂ v hn)

/-- Genuine full joint jets of the Euclidean-coordinate NEWshort amplitude have no spectral scale loss. -/
theorem exists_joint_bound (N : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ Y₁ Y₂ v : ℝ),
      1 ≤ Δ → Δ ≤ T → 0 < Y₁ → 0 < Y₂ →
      ∀ j ≤ N, ∀ p : Param × Vector, ‖iteratedFDeriv ℝ j (amplitude χ T Δ Y₁ Y₂ v) p‖ ≤ C := by
  let K : Set (Param × Vector) := parameterBox ×ˢ commonSupport
  have hK : IsCompact K := compact_parameterBox.prod compact_commonSupport
  obtain ⟨D,hD,hDb⟩ := CompactJetBounds.exists_jet_bound contDiff_geometry hK N
  obtain ⟨B,hB,hBb⟩ := AdmissibleShortLocalizedJets.exists_joint_bound N
  refine ⟨(N.factorial : ℝ)*B*D^N,by positivity,?_⟩
  intro q χ T Δ Y₁ Y₂ v hΔ hDT hY₁ hY₂ j hj p
  by_cases hp : p ∈ K
  · have hF := AdmissibleShortLocalizedJets.contDiff_localized χ hΔ hDT hY₁ hY₂ v
    have h := norm_iteratedFDeriv_comp_le hF contDiff_geometry (n := j) (by simp) p
      (C := B) (D := D) (fun i hi => hBb χ T Δ Y₁ Y₂ v hΔ hDT hY₁ hY₂ i (hi.trans hj) _)
      (fun i hi hij => (hDb i (hij.trans hj) p hp).trans (by simpa using pow_le_pow_right₀ hD hi))
    exact h.trans (by gcongr)
  · have he : iteratedFDeriv ℝ j (amplitude χ T Δ Y₁ Y₂ v) p = 0 := by
      by_contra hn
      exact hp ((closure_minimal (support_amplitude χ T Δ Y₁ Y₂ v) hK.isClosed)
        (support_iteratedFDeriv_subset j hn))
    rw [he,norm_zero]
    positivity

end DirichletWeylBound.AdmissibleShortEuclideanJets
