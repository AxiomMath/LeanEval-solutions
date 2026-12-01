module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellOffResonantBroad
public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellBroadMellinMass

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff FourierTransform
namespace DirichletWeylBound.SinhShellOffResonantMellin
open ProductMellin SinhShellBroadMellinMass

/-- Every actual radial Mellin seminorm retains arbitrary small-y and upper-y nonstationary saving.
The threshold precedes all derivative/decay orders and every original parameter. -/
theorem exists_bound {P : Type*}(F : UniformLogProfileFamily P)(ρ : Fin 4→ℝ) :
    ∃K : ℝ,1≤K ∧ ∀M N J j l m : ℕ,∃C : ℝ,0<C ∧ ∀p : P,∀{q : ℕ}(χ : DirichletCharacter ℂ q)(σ s T Δ b Y₁ Y₂ u r R y : ℝ)
      (a : Fin 3→ℝ)(t : Space 4),
      σ^2=1 → s^2=1 → 1≤Δ → Δ^2≤T → |b|=T → 0<r → r≤1/2 → 4≤R →
      (K*|y|≤T*r ∨ 4*K*T*r≤|y| ∨ 0≤b*y) →
      (1+‖t‖)^J*‖mellin F p χ j l m σ s T Δ b Y₁ Y₂ u r R a (verticalLine ρ t) y‖≤
        C*(Real.exp u)^(-3/2:ℝ)/(1+Δ*r/2)^M/(T*r+|y|)^N := by
  classical
  obtain ⟨K,hK,hint⟩ := SinhShellOffResonantBroad.exists_integral_bound F ρ
  refine ⟨K,hK,?_⟩
  intro M N J j l m
  choose C hC hb using fun k : Fin (J+1)=>hint M N k.val j l m
  let B := 1+∑k,C k
  have hB : 0<B := by
    have hh : 0≤∑k,C k := Finset.sum_nonneg (fun k _=>(hC k).le)
    dsimp [B];linarith only [hh]
  have hCB (k : Fin (J+1)) : C k≤B := by
    have hh := Finset.single_le_sum (fun i _=>(hC i).le) (Finset.mem_univ k)
    dsimp [B];linarith only [hh]
  let D : ℝ := (1+2*Real.pi)^J*4^J*(J+1:ℕ)
  have hD : 0<D := by dsimp [D];positivity
  refine ⟨D*B,by positivity,?_⟩
  intro p q χ σ s T Δ b Y₁ Y₂ u r R y a t hσ hs hΔ hDT hbt hr hr1 hR hoff
  have hT0 : 0<T := by nlinarith only [hΔ,hDT]
  let f := SinhShellBroadDensityMass.weighted F p ρ χ j l m σ s T Δ b Y₁ Y₂ u r R y a
  let A := B*(Real.exp u)^(-3/2:ℝ)/(1+Δ*r/2)^M/(T*r+|y|)^N
  have hA : 0≤A := by dsimp [A];positivity
  have hf : ContDiff ℝ ∞ f := (SinhShellBroadDensityMass.smooth F p ρ χ j l m σ hs hΔ
    (by nlinarith only [hΔ,hDT] : Δ≤T) hbt.le Y₁ Y₂ u R hr a).comp (contDiff_id.prodMk contDiff_const)
  have hc : HasCompactSupport f := F.compact.of_isClosed_subset isClosed_closure
    (SinhShellBroadDensityMass.support F p ρ χ j l m σ s T Δ b Y₁ Y₂ u r R y a)
  have hj (k : ℕ)(hk : k≤J) : (∫z : Space 4,‖iteratedFDeriv ℝ k f z‖)≤A := by
    let i : Fin (J+1) := ⟨k,by omega⟩
    exact (hb i p χ σ s T Δ b Y₁ Y₂ u r R y a hσ hs hΔ hDT hbt hr hr1 hR hoff).2.trans
      (by dsimp [A];gcongr;exact hCB i)
  have h := QuantitativeMellinJets.fourier_bound hf hc J hA hj ((2*Real.pi)⁻¹ • t)
  have he : ‖t‖=(2*Real.pi)*‖(2*Real.pi)⁻¹ • t‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : (0:ℝ)<(2*Real.pi)⁻¹)]
    field_simp
  have hn : 1+‖t‖≤(1+2*Real.pi)*(1+‖(2*Real.pi)⁻¹ • t‖) := by
    rw [he];nlinarith [norm_nonneg ((2*Real.pi)⁻¹ • t),Real.pi_pos]
  rw [SinhShellBroadMellinMass.mellin_eq_fourier]
  change (1+‖t‖)^J*‖𝓕 f ((2*Real.pi)⁻¹ • t)‖≤_
  calc
    _ ≤ ((1+2*Real.pi)*(1+‖(2*Real.pi)⁻¹ • t‖))^J*‖𝓕 f ((2*Real.pi)⁻¹ • t)‖ := by gcongr
    _ = (1+2*Real.pi)^J*((1+‖(2*Real.pi)⁻¹ • t‖)^J*‖𝓕 f ((2*Real.pi)⁻¹ • t)‖) := by rw [mul_pow,mul_assoc]
    _ ≤ (1+2*Real.pi)^J*(4^J*(J+1:ℕ)*A) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by dsimp [D,A];ring

end DirichletWeylBound.SinhShellOffResonantMellin
