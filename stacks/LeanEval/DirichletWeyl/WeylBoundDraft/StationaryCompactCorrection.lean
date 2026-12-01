module

public import LeanEval.DirichletWeyl.WeylBoundDraft.StationaryCorrectionAmplitude

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real MeasureTheory Set
open scoped ContDiff
namespace DirichletWeylBound.StationaryCompactCorrection
open TriplePhaseGeometry TriplePhaseStationaryAmplitude StationaryCorrectionOperator StationaryCorrectionAmplitude

/-- Genuine derivatives of each signed quadratic coefficient with respect to its moving frequency parameters. -/
theorem exists_raw_bound {K : Set Param} (hK : IsCompact K) (J N : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ (f : Vector → ℂ), ContDiff ℝ ∞ f → ∀ B : ℝ, 0≤B →
      (∀ j≤N+2*J, ∀ u, ‖iteratedFDeriv ℝ j f u‖≤B) →
      ∀ s : ℝ, |s|≤1 → ∀ j≤N, ∀ a ∈ K,
      ‖iteratedFDeriv ℝ j (raw s J f) a‖≤C*B := by
  have hprod : IsCompact (K ×ˢ ({0} : Set Vector)) := hK.prod (isCompact_singleton)
  obtain ⟨C,hC,hCb⟩ := StationaryCorrectionAmplitude.exists_joint_bound hprod (N+2*J)
  have hinj : ContDiff ℝ ∞ (fun a : Param => (a,(0 : Vector))) := contDiff_id.prodMk contDiff_const
  obtain ⟨D,hD,hDb⟩ := CompactJetBounds.exists_jet_bound hinj hK N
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

/-- Uniform actual correction jets use precisely N+2J finite true spatial derivatives. -/
theorem exists_amplitude_bound {K : Set Param} (hK : IsCompact K) (J N : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Y₁ Y₂ s : ℝ),
      1≤T → 0<Y₁ → 0<Y₂ → |s|≤1 → ∀ j≤N, ∀ a ∈ K,
      ‖iteratedFDeriv ℝ j (amplitude χ T Y₁ Y₂ s J) a‖≤C := by
  obtain ⟨D,hD,hDb⟩ := exists_raw_bound hK J N
  obtain ⟨B,hB,hBb⟩ := CoshSpatialUnit.exists_unit_bound (N+2*J)
  refine ⟨D*B,mul_pos hD hB,?_⟩
  intro q χ T Y₁ Y₂ s hT hY₁ hY₂ hs j hj a ha
  exact hDb _ (CoshSpatialUnit.contDiff_unit χ hT hY₁ hY₂) B hB.le
    (hBb χ T Y₁ Y₂ hT hY₁ hY₂) s hs j hj a ha

end DirichletWeylBound.StationaryCompactCorrection
