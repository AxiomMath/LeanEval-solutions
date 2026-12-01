module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortFullLogGaussianBound
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortGaussianParameters

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.AdmissibleShortFullLogGaussianParameters
open AdmissibleShortFullLogGeometry AdmissibleShortFullLogGaussianAmplitude TriplePhaseStationaryJets

/-- Both logarithmic AFE scales are true independent Gaussian parameters. -/
def parameters (v : ℝ) (a : Fin 3 → ℝ) (w r₁ r₂ : ℝ) : Param :=
  WithLp.toLp 2 ![v,a 0,a 1,a 2,w,r₁,r₂]

lemma coordinates_parameters (v : ℝ) (a : Fin 3 → ℝ) (w r₁ r₂ : ℝ)
    (z : TriplePhaseGeometry.Vector) :
    coordinates (parameters v a w r₁ r₂,z)=((v,(a,z),w),(r₁,r₂)) := by
  have ha : (fun i : Fin 3 => parameters v a w r₁ r₂ ⟨i.val+1,by omega⟩)=a := by
    funext i
    fin_cases i <;> rfl
  change ((parameters v a w r₁ r₂ 0,((fun i : Fin 3 => parameters v a w r₁ r₂ ⟨i.val+1,by omega⟩),z),parameters v a w r₁ r₂ 4),_)=_
  rw [ha]
  rfl

lemma parameters_spectral (v : ℝ) (a : Fin 3 → ℝ) (w r₁ r₂ : ℝ) :
    parameters v a w r₁ r₂ 4=w := rfl

def compactProjection (v₀ v₁ : ℝ) (A : Set (Fin 3 → ℝ)) : Set Domain :=
  AdmissibleShortGaussianParameters.compactProjection v₀ v₁ A ×ˢ {(0,0)}

lemma isCompact_compactProjection (v₀ v₁ : ℝ) {A : Set (Fin 3 → ℝ)} (hA : IsCompact A) :
    IsCompact (compactProjection v₀ v₁ A) :=
  (AdmissibleShortGaussianParameters.isCompact_compactProjection v₀ v₁ hA).prod isCompact_singleton

lemma project_parameters {v₀ v₁ v w r₁ r₂ : ℝ} {A : Set (Fin 3 → ℝ)} {a : Fin 3 → ℝ}
    (hv : v∈Icc v₀ v₁) (ha : a∈A) {z : TriplePhaseGeometry.Vector} (hz : z∈commonSupport) :
    project (coordinates (parameters v a w r₁ r₂,z))∈compactProjection v₀ v₁ A := by
  rw [coordinates_parameters]
  exact ⟨⟨hv,⟨ha,hz⟩,rfl⟩,rfl⟩

/-- Every true logarithmic-scale and Gaussian-parameter jet obeys the sharp bound, uniformly
on both whole logarithmic AFE-scale lines and the whole independent spectral line. -/
theorem exists_bound (v₀ v₁ : ℝ) {A : Set (Fin 3 → ℝ)} (hA : IsCompact A)
    (M J n j l m : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (σ s T Δ b v w r₁ r₂ : ℝ) (a : Fin 3 → ℝ),
      σ^2=1 → s^2=1 → 1 ≤ Δ → Δ^2 ≤ T → |b|=T → v∈Icc v₀ v₁ → a∈A →
      ∀ X : ℝ, 1 ≤ X →
      ‖iteratedFDeriv ℝ J (fun u => iteratedFDeriv ℝ n
        (AdmissibleShortFullLogGaussianBound.packet χ j l m σ s T Δ b u) (parameters v a w r₁ r₂))
        (Real.log X)‖ ≤ C*X^(-3/2 : ℝ)/(1+|w|)^M := by
  obtain ⟨C,hC,hb⟩ := AdmissibleShortFullLogGaussianBound.exists_bound
    (isCompact_compactProjection v₀ v₁ hA) M J n j l m
  refine ⟨C,hC,?_⟩
  intro q χ σ s T Δ b v w r₁ r₂ a hσ hs hΔ hDT hbt hv ha X hX
  exact hb χ σ s T Δ b hσ hs hΔ hDT hbt (parameters v a w r₁ r₂)
    (fun _ hz => project_parameters hv ha hz) X hX

/-- Specialization is the literal original five-parameter Gaussian, not an assumed envelope. -/
lemma packet_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (σ s T Δ b Y₁ Y₂ u v w : ℝ) (a : Fin 3 → ℝ) :
    AdmissibleShortFullLogGaussianBound.packet χ j l m σ s T Δ b u
      (parameters v a w (Real.log Y₁) (Real.log Y₂)) =
    AdmissibleShortGaussianBound.packet χ j l m σ s T Δ b Y₁ Y₂ u
      (AdmissibleShortGaussianParameters.parameters v a w) := by
  unfold AdmissibleShortFullLogGaussianBound.packet AdmissibleShortGaussianBound.packet
    TriplePhaseParameterJets.family
  apply integral_congr_ae
  filter_upwards [] with z
  congr 1

end DirichletWeylBound.AdmissibleShortFullLogGaussianParameters
