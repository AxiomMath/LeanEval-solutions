module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortIndependentPacket
public import LeanEval.DirichletWeyl.WeylBoundDraft.TriplePhaseLocalJointJetBound

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.AdmissibleShortGaussianAmplitude
open TriplePhaseGeometry AdmissibleShortIndependentGeometry
abbrev Param := EuclideanSpace ℝ (Fin 5)

/-- Five independent parameters: v, the three stationary parameters, and w. -/
def coordinatesLinear : (Param × Vector) →ₗ[ℝ] Domain where
  toFun x := (x.1 0,((fun i : Fin 3 => x.1 ⟨i.val+1,by omega⟩),x.2),x.1 4)
  map_add' x y := by ext <;> simp
  map_smul' r x := by ext <;> simp

def coordinates : (Param × Vector) →L[ℝ] Domain := coordinatesLinear.toContinuousLinearMap

lemma coordinates_apply (x : Param × Vector) :
    coordinates x=(x.1 0,((fun i : Fin 3 => x.1 ⟨i.val+1,by omega⟩),x.2),x.1 4) := rfl

/-- The actual corrected stationary amplitude before its spatial Gaussian integral. -/
def amplitude {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (s T Δ b Y₁ Y₂ : ℝ) (x : Param × Vector) : ℂ :=
  AdmissibleShortIndependentPacket.packetJet χ j l m s T Δ b Y₁ Y₂ (coordinates x)

lemma contDiff_amplitude {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {s T Δ b : ℝ} (hs : s^2=1) (hΔ : 1 ≤ Δ) (hDT : Δ ≤ T) (hb : |b| ≤ T) (Y₁ Y₂ : ℝ) :
    ContDiff ℝ ∞ (amplitude χ j l m s T Δ b Y₁ Y₂) :=
  (AdmissibleShortIndependentPacket.contDiff_packetJet χ j l m hs hΔ hDT hb Y₁ Y₂).comp coordinates.contDiff

/-- The literal stationary partition puts the spatial support in the fixed Gaussian support. -/
lemma multiplier_support (p : Domain) (hp : multiplier p≠0) :
    p.2.1.2∈TriplePhaseStationaryJets.commonSupport := by
  have hθ : StationaryFrequencyCutoff.theta (movingConfig p).1≠0 := by
    intro h
    exact hp (by simp [multiplier,h])
  have ha : (movingConfig p).1∈TriplePhaseStationaryAmplitude.parameterBox :=
    StationaryFrequencyCutoff.support_theta hθ
  have hs : Function.support (fun z : Vector => (DyadicRescale.profile z:ℂ)) ⊆
      TriplePhaseStationaryAmplitude.sourceBox := by
    intro z hz
    apply RescaledMinusJets.profile_support
    intro h
    exact hz (by simp [h])
  apply TriplePhaseStationaryJets.support_transformed_subset ha hs
  intro h
  apply hp
  change (StationaryFrequencyCutoff.theta (movingConfig p).1:ℂ)*
    TriplePhaseStationaryAmplitude.multiplier (movingConfig p)*
    (DyadicRescale.profile (inverse p):ℂ)=0
  have he : TriplePhaseStationaryAmplitude.multiplier (movingConfig p)*
      (DyadicRescale.profile (inverse p):ℂ)=0 := h
  calc
    _ = (StationaryFrequencyCutoff.theta (movingConfig p).1:ℂ)*
      (TriplePhaseStationaryAmplitude.multiplier (movingConfig p)*(DyadicRescale.profile (inverse p):ℂ)) := by ring
    _ = 0 := by rw [he,mul_zero]

lemma amplitude_zero {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (s T Δ b Y₁ Y₂ : ℝ) (p : Param) (z : Vector)
    (hz : z∉TriplePhaseStationaryJets.commonSupport) : amplitude χ j l m s T Δ b Y₁ Y₂ (p,z)=0 := by
  have hm : multiplier (coordinates (p,z))=0 := by
    by_contra hn
    exact hz (multiplier_support _ hn)
  simp only [amplitude,AdmissibleShortIndependentPacket.packetJet,hm,zero_mul]

/-- Full five-parameter/spatial jets retain arbitrary w-decay with constants independent of all physical scales. -/
theorem exists_decay {K : Set Domain} (hK : IsCompact K) (M N j l m : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (s T Δ b Y₁ Y₂ : ℝ),
      s^2=1 → 1 ≤ Δ → Δ^2 ≤ T → |b|=T → ∀ x : Param × Vector,
      project (coordinates x)∈K →
      ‖iteratedFDeriv ℝ N (amplitude χ j l m s T Δ b Y₁ Y₂) x‖ ≤ C/(1+|x.1 4|)^M := by
  obtain ⟨C,hC,hb⟩ := AdmissibleShortIndependentPacket.exists_decay hK M N j l m
  refine ⟨C*(‖coordinates‖+1)^N,by positivity,?_⟩
  intro q χ s T Δ b Y₁ Y₂ hs hΔ hDT hbt x hx
  have hDT' : Δ ≤ T := by nlinarith
  have hf := AdmissibleShortIndependentPacket.contDiff_packetJet χ j l m hs hΔ hDT' hbt.le Y₁ Y₂
  change ‖iteratedFDeriv ℝ N ((AdmissibleShortIndependentPacket.packetJet χ j l m s T Δ b Y₁ Y₂) ∘ coordinates) x‖ ≤ _
  rw [coordinates.iteratedFDeriv_comp_right hf x (by simp : (N:ℕ∞ω) ≤ ∞)]
  calc
    _ ≤ ‖iteratedFDeriv ℝ N (AdmissibleShortIndependentPacket.packetJet χ j l m s T Δ b Y₁ Y₂) (coordinates x)‖*
        ∏ _i : Fin N, ‖coordinates‖ := ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ (C/(1+|x.1 4|)^M)*(‖coordinates‖+1)^N := by
      simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
      gcongr
      · exact hb χ s T Δ b Y₁ Y₂ hs hΔ hDT hbt (coordinates x) hx
      · linarith
    _ = _ := by ring

end DirichletWeylBound.AdmissibleShortGaussianAmplitude
