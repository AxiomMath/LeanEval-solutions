module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortGaussianBound

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.AdmissibleShortGaussianParameters
open AdmissibleShortIndependentGeometry AdmissibleShortGaussianAmplitude TriplePhaseStationaryJets

/-- Actual independent parameter vector; the final coordinate becomes Delta*v only at evaluation. -/
def parameters (v : ℝ) (a : Fin 3 → ℝ) (w : ℝ) : Param := WithLp.toLp 2 ![v,a 0,a 1,a 2,w]

lemma coordinates_parameters (v : ℝ) (a : Fin 3 → ℝ) (w : ℝ) (z : TriplePhaseGeometry.Vector) :
    coordinates (parameters v a w,z)=(v,(a,z),w) := by
  have ha : (fun i : Fin 3 => parameters v a w ⟨i.val+1,by omega⟩)=a := by
    funext i
    fin_cases i <;> rfl
  change (parameters v a w 0,((fun i : Fin 3 => parameters v a w ⟨i.val+1,by omega⟩),z),parameters v a w 4)=_
  rw [ha]
  rfl

lemma parameters_last (v : ℝ) (a : Fin 3 → ℝ) (w : ℝ) : parameters v a w 4=w := rfl

/-- A fixed projected compact chart with no restriction on the scaled spectral variable. -/
def compactProjection (v₀ v₁ : ℝ) (A : Set (Fin 3 → ℝ)) : Set Domain :=
  Icc v₀ v₁ ×ˢ ((A ×ˢ commonSupport) ×ˢ {0})

lemma isCompact_compactProjection (v₀ v₁ : ℝ) {A : Set (Fin 3 → ℝ)} (hA : IsCompact A) :
    IsCompact (compactProjection v₀ v₁ A) :=
  isCompact_Icc.prod ((hA.prod compact_commonSupport).prod isCompact_singleton)

lemma project_parameters {v₀ v₁ v w : ℝ} {A : Set (Fin 3 → ℝ)} {a : Fin 3 → ℝ}
    (hv : v∈Icc v₀ v₁) (ha : a∈A) {z : TriplePhaseGeometry.Vector} (hz : z∈commonSupport) :
    project (coordinates (parameters v a w,z))∈compactProjection v₀ v₁ A := by
  rw [coordinates_parameters]
  exact ⟨hv,⟨ha,hz⟩,rfl⟩

/-- Sharp genuine Gaussian jets on each fixed physical-v/stationary-parameter chart,
uniform on the entire independent w-line. -/
theorem exists_bound (v₀ v₁ : ℝ) {A : Set (Fin 3 → ℝ)} (hA : IsCompact A)
    (M J n j l m : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (σ s T Δ b Y₁ Y₂ v w : ℝ) (a : Fin 3 → ℝ),
      σ^2=1 → s^2=1 → 1 ≤ Δ → Δ^2 ≤ T → |b|=T → v∈Icc v₀ v₁ → a∈A →
      ∀ X : ℝ, 1 ≤ X →
      ‖iteratedFDeriv ℝ J (fun u => iteratedFDeriv ℝ n
        (AdmissibleShortGaussianBound.packet χ j l m σ s T Δ b Y₁ Y₂ u) (parameters v a w))
        (Real.log X)‖ ≤ C*X^(-3/2 : ℝ)/(1+|w|)^M := by
  obtain ⟨C,hC,hb⟩ := AdmissibleShortGaussianBound.exists_bound
    (isCompact_compactProjection v₀ v₁ hA) M J n j l m
  refine ⟨C,hC,?_⟩
  intro q χ σ s T Δ b Y₁ Y₂ v w a hσ hs hΔ hDT hbt hv ha X hX
  exact hb χ σ s T Δ b Y₁ Y₂ hσ hs hΔ hDT hbt (parameters v a w)
    (fun _ hz => project_parameters hv ha hz) X hX

end DirichletWeylBound.AdmissibleShortGaussianParameters
