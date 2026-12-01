module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellPhysicalSpectrum
public import LeanEval.DirichletWeyl.WeylBoundDraft.PhysicalCoefficientConvergence
public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellCoefficientEntire

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.SinhShellFixedCoefficient
open ProductMellin

/-- Every fixed genuine positive cutoff admits the full coefficient envelope;
its cutoff is chosen independently of the real contour and derivative orders. -/
theorem exists_bound {P : Type*}(F : UniformLogProfileFamily P)(K : ℝ)(hK : 1≤K)
    (ρ : Fin 4→ℝ)(M N J j l m : ℕ) : ∃C : ℝ,0<C ∧
    ∀p : P,∀{q : ℕ}(χ : DirichletCharacter ℂ q)(σ s T Δ b Y₁ Y₂ u r R U : ℝ)(a : Fin 3→ℝ),
    σ^2=1 → s^2=1 → 1≤Δ → Δ^2≤T → |b|=T → 0<r → r≤1/2 → 4≤R → 1≤T*r → 1≤U →
    ∀t : Space 4,∀y : ℝ,(1+‖t‖)^J*
      ‖SinhShellCoefficientMass.coefficient F p (PositiveIntervalCutoff.cutoff (1/K) K)
        χ j l m σ s T Δ b Y₁ Y₂ u r R U a (verticalLine ρ t) y‖≤
      C*r*(Real.exp u)^(-3/2:ℝ)/(1+Δ*r/2)^M/Real.sqrt U/Real.sqrt (T*r)/(1+|y|/(T*r))^N := by
  have hK0 : 0<K := lt_of_lt_of_le zero_lt_one hK
  let η := PositiveIntervalCutoff.cutoff (1/K) K
  let u₀ := Real.log ((1/K)/2)
  let u₁ := Real.log (2*K)
  have hlo : 0<(1/K)/2 := by positivity
  have hhi : 0<2*K := by positivity
  have hlt : (1/K)/2<2*K := by
    have h := (div_le_one hK0).mpr hK
    nlinarith only [h,hK]
  have hu : u₀<u₁ := Real.log_lt_log hlo hlt
  have hη : ContDiff ℝ ∞ η := PositiveIntervalCutoff.contDiff _ _
  have hsupport : Function.support η⊆Icc (Real.exp u₀) (Real.exp u₁) := by
    dsimp only [u₀,u₁]
    rw [Real.exp_log hlo,Real.exp_log hhi]
    exact PositiveIntervalCutoff.support (by positivity) hK0
  obtain ⟨B,hB,hjets⟩ := CompactJetBounds.exists_jet_bound
    (ExponentialPhaseMellin.contDiff_logAmplitude hη) isCompact_Icc 5
  have hj (k : ℕ)(hk : k≤5)(z : ℝ)(hz : z∈Icc u₀ u₁) :
      ‖iteratedDeriv k (ExponentialPhaseMellin.logAmplitude η) z‖≤B := by
    simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using hjets k hk z hz
  obtain ⟨D,hD,hd⟩ := SinhShellCoefficientEnvelope.exists_bound F ρ M N J j l m hu
  refine ⟨D*B,by positivity,?_⟩
  intro p q χ σ s T Δ b Y₁ Y₂ u r R U a hσ hs hΔ hDT hbt hr hr1 hR hTr hU t y
  exact hd η hη hsupport B (by linarith only [hB]) hj p χ σ s T Δ b Y₁ Y₂ u r R U y a t
    hσ hs hΔ hDT hbt hr hr1 hR hTr hU

/-- Actual fixed-cutoff principal coefficient convergence, including every sheared y slice. -/
lemma integrable {P : Type*}(F : UniformLogProfileFamily P)(p : P)(K : ℝ)(hK : 1≤K)(ρ : Fin 4→ℝ)
    {q : ℕ}(χ : DirichletCharacter ℂ q)(j l m : ℕ)(σ s T Δ b Y₁ Y₂ u r R U : ℝ)(a : Fin 3→ℝ)
    (hσ : σ^2=1)(hs : s^2=1)(hΔ : 1≤Δ)(hDT : Δ^2≤T)(hbt : |b|=T)(hr : 0<r)
    (hr1 : r≤1/2)(hR : 4≤R)(hTr : 1≤T*r)(hU : 1≤U) :
    let E := SinhShellCoefficientMass.coefficient F p (PositiveIntervalCutoff.cutoff (1/K) K)
      χ j l m σ s T Δ b Y₁ Y₂ u r R U a
    Continuous (fun p : Space 4×ℝ=>E (verticalLine ρ p.1) p.2) ∧
    Integrable (fun p : Space 4×ℝ=>‖E (verticalLine ρ p.1) p.2‖) ∧
    ∀z : ℝ,∀t : Space 4,Integrable (fun y : ℝ=>ShortMellinSeparation.character z y*
      E (CubicPhaseMellin.shift (verticalLine ρ t) (-y)) y) := by
  dsimp only
  obtain ⟨C,hC,hb⟩ := exists_bound F K hK ρ 0 4 9 j l m
  have hcont := (SinhShellPhysicalSpectrum.coefficient_smooth F p ρ (lt_of_lt_of_le zero_lt_one hK)
    χ j l m σ hs hΔ (by nlinarith only [hΔ,hDT]) hbt.le Y₁ Y₂ u R U hr a).continuous
  have hbound := hb p χ σ s T Δ b Y₁ Y₂ u r R U a hσ hs hΔ hDT hbt hr hr1 hR hTr hU
  have hA : 0≤C*r*(Real.exp u)^(-3/2:ℝ)/(1+Δ*r/2)^0/Real.sqrt U/Real.sqrt (T*r) := by positivity
  have hW : 0<T*r := lt_of_lt_of_le zero_lt_one hTr
  exact ⟨hcont,PhysicalCoefficientConvergence.joint _ ρ hcont hA hW hbound,
    fun z t=>PhysicalCoefficientConvergence.slice _ ρ hcont hA hW hbound z t⟩

end DirichletWeylBound.SinhShellFixedCoefficient
