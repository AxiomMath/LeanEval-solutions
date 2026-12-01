module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortFullLogPacket
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortGaussianAmplitude

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.AdmissibleShortFullLogGaussianAmplitude
open TriplePhaseGeometry AdmissibleShortFullLogGeometry
abbrev Param := EuclideanSpace ℝ (Fin 7)

/-- Seven independent parameters: v, three stationary parameters, w, logY1 and logY2. -/
def coordinatesLinear : (Param × Vector) →ₗ[ℝ] Domain where
  toFun x := ((x.1 0,((fun i : Fin 3 => x.1 ⟨i.val+1,by omega⟩),x.2),x.1 4),(x.1 5,x.1 6))
  map_add' x y := by ext <;> simp
  map_smul' r x := by ext <;> simp

def coordinates : (Param × Vector) →L[ℝ] Domain := coordinatesLinear.toContinuousLinearMap

lemma coordinates_apply (x : Param × Vector) :
    coordinates x=((x.1 0,((fun i : Fin 3 => x.1 ⟨i.val+1,by omega⟩),x.2),x.1 4),(x.1 5,x.1 6)) := rfl

/-- The actual corrected stationary amplitude before its spatial Gaussian integral. -/
def amplitude {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (s T Δ b : ℝ) (x : Param × Vector) : ℂ :=
  AdmissibleShortFullLogPacket.packetJet χ j l m s T Δ b (coordinates x)

lemma contDiff_amplitude {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {s T Δ b : ℝ} (hs : s^2=1) (hΔ : 1 ≤ Δ) (hDT : Δ ≤ T) (hb : |b| ≤ T) :
    ContDiff ℝ ∞ (amplitude χ j l m s T Δ b) :=
  (AdmissibleShortFullLogPacket.contDiff_packetJet χ j l m hs hΔ hDT hb).comp coordinates.contDiff

/-- The literal multiplier retains the already verified fixed spatial support. -/
lemma multiplier_support (p : Domain) (hp : multiplier p≠0) :
    p.1.2.1.2∈TriplePhaseStationaryJets.commonSupport :=
  AdmissibleShortGaussianAmplitude.multiplier_support p.1 hp

lemma amplitude_zero {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (s T Δ b : ℝ) (p : Param) (z : Vector)
    (hz : z∉TriplePhaseStationaryJets.commonSupport) : amplitude χ j l m s T Δ b (p,z)=0 := by
  have hm : multiplier (coordinates (p,z))=0 := by
    by_contra hn
    exact hz (multiplier_support _ hn)
  simp only [amplitude,AdmissibleShortFullLogPacket.packetJet,hm,zero_mul]

/-- Full seven-parameter/spatial jets retain arbitrary w-decay with constants independent of all physical scales. -/
theorem exists_decay {K : Set Domain} (hK : IsCompact K) (M N j l m : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (s T Δ b : ℝ),
      s^2=1 → 1 ≤ Δ → Δ^2 ≤ T → |b|=T → ∀ x : Param × Vector,
      project (coordinates x)∈K →
      ‖iteratedFDeriv ℝ N (amplitude χ j l m s T Δ b) x‖ ≤ C/(1+|x.1 4|)^M := by
  obtain ⟨C,hC,hb⟩ := AdmissibleShortFullLogPacket.exists_decay hK M N j l m
  refine ⟨C*(‖coordinates‖+1)^N,by positivity,?_⟩
  intro q χ s T Δ b hs hΔ hDT hbt x hx
  have hDT' : Δ ≤ T := by nlinarith
  have hf := AdmissibleShortFullLogPacket.contDiff_packetJet χ j l m hs hΔ hDT' hbt.le
  change ‖iteratedFDeriv ℝ N ((AdmissibleShortFullLogPacket.packetJet χ j l m s T Δ b) ∘ coordinates) x‖ ≤ _
  rw [coordinates.iteratedFDeriv_comp_right hf x (by simp : (N:ℕ∞ω) ≤ ∞)]
  calc
    _ ≤ ‖iteratedFDeriv ℝ N (AdmissibleShortFullLogPacket.packetJet χ j l m s T Δ b) (coordinates x)‖*
        ∏ _i : Fin N, ‖coordinates‖ := ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ (C/(1+|x.1 4|)^M)*(‖coordinates‖+1)^N := by
      simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
      gcongr
      · exact hb χ s T Δ b hs hΔ hDT hbt (coordinates x) hx
      · linarith
    _ = _ := by ring

end DirichletWeylBound.AdmissibleShortFullLogGaussianAmplitude
