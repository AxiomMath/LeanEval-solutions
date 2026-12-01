module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ScalarMellinPhaseSup
public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellBroadMellinMass

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.SinhShellCoefficientMass
open ProductMellin ExponentialPhaseMellin

/-- The actual MINUS scalar Mellin coefficient, with its signed phase and shell measure factor. -/
def coefficient {P : Type*}(F : UniformLogProfileFamily P)(p : P)(η : ℝ→ℂ)
    {q : ℕ}(χ : DirichletCharacter ℂ q)(j l m : ℕ)
    (σ s T Δ b Y₁ Y₂ u r R U : ℝ)(a : Fin 3→ℝ)(v : Fin 4→ℂ)(y : ℝ) : ℂ :=
  (r:ℂ)*ShortExponentialMultiplier.kernel η (-2*Real.pi*σ*U) y*
    SinhShellBroadMellinMass.mellin F p χ j l m σ s T Δ b Y₁ Y₂ u r R a v y

/-- The true scalar multiplier and broad Mellin density have an integrable degree-four joint
mass, retaining dv=r dw and the explicit square-root phase scale. -/
theorem exists_bound {P : Type*}(F : UniformLogProfileFamily P)(ρ : Fin 4→ℝ)(M j l m : ℕ)
    {u₀ u₁ : ℝ}(hu : u₀<u₁) :
    ∃C : ℝ,0<C ∧ ∀η : ℝ→ℂ,ContDiff ℝ ∞ η → Function.support η⊆Icc (Real.exp u₀) (Real.exp u₁) →
    ∀B : ℝ,0≤B → (∀k≤5,∀z∈Icc u₀ u₁,‖iteratedDeriv k (logAmplitude η) z‖≤B) →
    ∀p : P,∀{q : ℕ}(χ : DirichletCharacter ℂ q)(σ s T Δ b Y₁ Y₂ u r R U : ℝ)(a : Fin 3→ℝ),
      σ^2=1 → s^2=1 → 1≤Δ → Δ^2≤T → |b|=T → 0<r → r≤1/2 → 4≤R → 1≤T*r → 1≤U →
      Integrable (fun x : Space 4×ℝ=>(1+‖verticalLine ρ x.1‖)^4*
        ‖coefficient F p η χ j l m σ s T Δ b Y₁ Y₂ u r R U a (verticalLine ρ x.1) x.2‖) ∧
      (∫x : Space 4×ℝ,(1+‖verticalLine ρ x.1‖)^4*
        ‖coefficient F p η χ j l m σ s T Δ b Y₁ Y₂ u r R U a (verticalLine ρ x.1) x.2‖)≤
        C*B*r*(Real.exp u)^(-3/2:ℝ)/(1+Δ*r/2)^M*Real.sqrt (T*r)/Real.sqrt U := by
  obtain ⟨C₁,hC₁,h₁⟩ := ScalarMellinPhaseSup.exists_bound hu
  obtain ⟨C₂,hC₂,h₂⟩ := SinhShellBroadMellinMass.exists_bound F ρ M j l m
  refine ⟨C₁*C₂,by positivity,?_⟩
  intro η hη heta B hB hj p q χ σ s T Δ b Y₁ Y₂ u r R U a hσ hs hΔ hDT hbt hr hr1 hR hTr hU
  have hU0 : 0<U := lt_of_lt_of_le zero_lt_one hU
  have habs : |σ|=1 := by
    have h := sq_abs σ
    nlinarith [abs_nonneg σ]
  have hP : |-2*Real.pi*σ*U|=2*Real.pi*U := by
    rw [abs_mul,abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos Real.pi_pos,habs,abs_of_pos hU0]
    ring
  have hPU : U≤|-2*Real.pi*σ*U| := by rw [hP];nlinarith [Real.pi_gt_three]
  have hk (y : ℝ) : ‖ShortExponentialMultiplier.kernel η (-2*Real.pi*σ*U) y‖≤C₁*B/Real.sqrt U :=
    (h₁ η hη heta _ y B (hU.trans hPU) hB hj).trans
      (div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hU0) (Real.sqrt_le_sqrt hPU))
  let W : Space 4×ℝ→ℝ := fun x=>(1+‖verticalLine ρ x.1‖)^4*
    ‖SinhShellBroadMellinMass.mellin F p χ j l m σ s T Δ b Y₁ Y₂ u r R a (verticalLine ρ x.1) x.2‖
  let V : Space 4×ℝ→ℝ := fun x=>(1+‖verticalLine ρ x.1‖)^4*
    ‖coefficient F p η χ j l m σ s T Δ b Y₁ Y₂ u r R U a (verticalLine ρ x.1) x.2‖
  have hmass := h₂ p χ σ s T Δ b Y₁ Y₂ u r R a hσ hs hΔ hDT hbt hr hr1 hR hTr
  have hWi : Integrable W := hmass.1
  have he (x : Space 4×ℝ) : V x=r*‖ShortExponentialMultiplier.kernel η (-2*Real.pi*σ*U) x.2‖*W x := by
    simp only [V,W,coefficient,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
    ring
  have hVmeas : AEStronglyMeasurable V := by
    have hkc := (ScalarMellinPhaseSup.smooth hη heta (-2*Real.pi*σ*U)).continuous
    have h : AEStronglyMeasurable (fun x : Space 4×ℝ=>r*‖ShortExponentialMultiplier.kernel η (-2*Real.pi*σ*U) x.2‖*W x) :=
      ((continuous_const.mul (hkc.comp continuous_snd).norm).aestronglyMeasurable).mul hWi.aestronglyMeasurable
    exact h.congr (Filter.Eventually.of_forall (fun x=>(he x).symm))
  have hbound (x : Space 4×ℝ) : V x≤(r*C₁*B/Real.sqrt U)*W x := by
    rw [he]
    calc
      _ ≤ r*(C₁*B/Real.sqrt U)*W x := by gcongr;exact hk x.2
      _ = _ := by ring
  have hVi : Integrable V := (hWi.const_mul (r*C₁*B/Real.sqrt U)).mono' hVmeas
    (Filter.Eventually.of_forall (fun x=>by
      rw [Real.norm_of_nonneg (by dsimp [V];positivity)]
      exact hbound x))
  refine ⟨hVi,?_⟩
  calc
    _ ≤ ∫x : Space 4×ℝ,(r*C₁*B/Real.sqrt U)*W x := integral_mono hVi (hWi.const_mul _) hbound
    _ = (r*C₁*B/Real.sqrt U)*(∫x : Space 4×ℝ,W x) := integral_const_mul _ _
    _ ≤ (r*C₁*B/Real.sqrt U)*(C₂*(Real.exp u)^(-3/2:ℝ)/(1+Δ*r/2)^M*Real.sqrt (T*r)) :=
      mul_le_mul_of_nonneg_left hmass.2 (by positivity)
    _ = _ := by ring

end DirichletWeylBound.SinhShellCoefficientMass
