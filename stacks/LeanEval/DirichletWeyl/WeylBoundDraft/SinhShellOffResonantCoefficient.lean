module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellOffResonantMellin
public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellCoefficientMass

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.SinhShellOffResonantCoefficient
open ProductMellin ExponentialPhaseMellin SinhShellCoefficientMass

/-- The literal scalar coefficient has arbitrary radial and nonstationary spectral saving.
The original scalar kernel and dv=r dw are retained; no exact spectral support is asserted. -/
theorem exists_bound {P : Type*}(F : UniformLogProfileFamily P)(ρ : Fin 4→ℝ)
    {u₀ u₁ : ℝ}(hu : u₀<u₁) :
    ∃K : ℝ,1≤K ∧ ∀M N J j l m : ℕ,∃C : ℝ,0<C ∧ ∀η : ℝ→ℂ,ContDiff ℝ ∞ η → Function.support η⊆Icc (Real.exp u₀) (Real.exp u₁) →
    ∀B : ℝ,0≤B → (∀k≤5,∀z∈Icc u₀ u₁,‖iteratedDeriv k (logAmplitude η) z‖≤B) →
    ∀p : P,∀{q : ℕ}(χ : DirichletCharacter ℂ q)(σ s T Δ b Y₁ Y₂ u r R U y : ℝ)
      (a : Fin 3→ℝ)(t : Space 4),
      σ^2=1 → s^2=1 → 1≤Δ → Δ^2≤T → |b|=T → 0<r → r≤1/2 → 4≤R → 1≤U →
      (K*|y|≤T*r ∨ 4*K*T*r≤|y| ∨ 0≤b*y) →
      (1+‖t‖)^J*‖coefficient F p η χ j l m σ s T Δ b Y₁ Y₂ u r R U a (verticalLine ρ t) y‖≤
        C*B*r*(Real.exp u)^(-3/2:ℝ)/(1+Δ*r/2)^M/Real.sqrt U/(T*r+|y|)^N := by
  obtain ⟨C₁,hC₁,h₁⟩ := ScalarMellinPhaseSup.exists_bound hu
  obtain ⟨K,hK,hmellin⟩ := SinhShellOffResonantMellin.exists_bound F ρ
  refine ⟨K,hK,?_⟩
  intro M N J j l m
  obtain ⟨C₂,hC₂,h₂⟩ := hmellin M N J j l m
  refine ⟨C₁*C₂,by positivity,?_⟩
  intro η hη heta B hB hj p q χ σ s T Δ b Y₁ Y₂ u r R U y a t hσ hs hΔ hDT hbt hr hr1 hR hU hoff
  have hT0 : 0<T := by nlinarith only [hΔ,hDT]
  have hU0 : 0<U := lt_of_lt_of_le zero_lt_one hU
  have habs : |σ|=1 := by
    have h := sq_abs σ
    nlinarith [abs_nonneg σ]
  have hP : |-2*Real.pi*σ*U|=2*Real.pi*U := by
    rw [abs_mul,abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos Real.pi_pos,habs,abs_of_pos hU0]
    ring
  have hPU : U≤|-2*Real.pi*σ*U| := by rw [hP];nlinarith [Real.pi_gt_three]
  have hk : ‖ShortExponentialMultiplier.kernel η (-2*Real.pi*σ*U) y‖≤C₁*B/Real.sqrt U :=
    (h₁ η hη heta _ y B (hU.trans hPU) hB hj).trans
      (div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hU0) (Real.sqrt_le_sqrt hPU))
  have hm := h₂ p χ σ s T Δ b Y₁ Y₂ u r R y a t hσ hs hΔ hDT hbt hr hr1 hR hoff
  simp only [coefficient,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  calc
    _ = r*‖ShortExponentialMultiplier.kernel η (-2*Real.pi*σ*U) y‖*
        ((1+‖t‖)^J*‖SinhShellBroadMellinMass.mellin F p χ j l m σ s T Δ b Y₁ Y₂ u r R a (verticalLine ρ t) y‖) := by ring
    _ ≤ (r*(C₁*B/Real.sqrt U))*
        (C₂*(Real.exp u)^(-3/2:ℝ)/(1+Δ*r/2)^M/(T*r+|y|)^N) := by gcongr
    _ = _ := by ring

end DirichletWeylBound.SinhShellOffResonantCoefficient
