module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortZeroCoshLocalization
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortZeroSinhLocalization
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortZeroUnitFourier

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex MeasureTheory Set
namespace DirichletWeylBound.AdmissibleShortZeroSupport
open CoupledPoissonWeight DyadicRescale
open scoped FourierTransform

lemma sqrt_bounds {u : Space} (hu : profile u≠0) :
    1/4≤Real.sqrt (u 0*u 1*u 2) ∧ Real.sqrt (u 0*u 1*u 2)≤3 := by
  obtain ⟨h0,h0'⟩ := RescaledMinusJets.profile_support hu 0
  obtain ⟨h1,h1'⟩ := RescaledMinusJets.profile_support hu 1
  obtain ⟨h2,h2'⟩ := RescaledMinusJets.profile_support hu 2
  have hp : 0≤u 0*u 1*u 2 := mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have hlo : (1/8:ℝ)≤u 0*u 1*u 2 := by
    calc
      _ = (1/2:ℝ)*(1/2)*(1/2) := by norm_num
      _ ≤ _ := by gcongr
  have hhi : u 0*u 1*u 2≤8 := by
    calc
      _ ≤ (2:ℝ)*2*2 := by gcongr
      _ = _ := by norm_num
  constructor
  · rw [Real.le_sqrt (by norm_num) hp]
    linarith
  · rw [Real.sqrt_le_iff]
    constructor <;> linarith

lemma small_argument {T X : ℝ} (_hT : 0<T) (hX : 0<X) (hx : X<T/(16*Real.pi))
    {u : Space} (hu : profile u≠0) : 4*Real.pi*X*Real.sqrt (u 0*u 1*u 2)<T := by
  have hs := sqrt_bounds hu
  have h := (lt_div_iff₀ (by positivity : 0<16*Real.pi)).mp hx
  have hp : 0<4*Real.pi*X := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hs.2 hp.le]

lemma large_argument {T X : ℝ} (hT : 0<T) (hx : 4*T<X)
    {u : Space} (hu : profile u≠0) : 4*T<4*Real.pi*X*Real.sqrt (u 0*u 1*u 2) := by
  have hs := sqrt_bounds hu
  have hX : 0<X := by linarith
  have hp : 0<4*Real.pi*X := by positivity
  have hpi := Real.pi_gt_three
  nlinarith [mul_le_mul_of_nonneg_left hs.1 hp.le]

def mass : ℝ := |(∫u : Space,|profile u|)|+1
lemma mass_pos : 0<mass := by unfold mass;positivity

/-- L1 control on the actual fixed profile gives uniform control at every Fourier frequency. -/
lemma fourier_bound (f : Space→ℂ) {E : ℝ} (hE : 0≤E)
    (hf : ∀u,profile u≠0 → ‖f u‖≤E) (ξ : Space) :
    ‖𝓕 (fun u => (profile u:ℂ)*f u) ξ‖≤mass*E := by
  have hp : Integrable (fun u : Space=>|profile u|) :=
    (contDiff_profile.continuous.integrable_of_hasCompactSupport compact_profile).abs
  rw [Real.fourier_eq']
  have hb (u : Space) : ‖Complex.exp (((-2*Real.pi*inner ℝ u ξ:ℝ):ℂ)*I) • ((profile u:ℂ)*f u)‖≤|profile u| * E := by
    have hn : ‖Complex.exp (((-2*Real.pi*inner ℝ u ξ:ℝ):ℂ)*I)‖=1 := by rw [Complex.norm_exp];simp
    rw [norm_smul,hn,one_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    by_cases hu : profile u=0
    · simp [hu]
    · exact mul_le_mul_of_nonneg_left (hf u hu) (abs_nonneg _)
  have hi := norm_integral_le_of_norm_le (hp.mul_const E) (Filter.Eventually.of_forall hb)
  rw [integral_mul_const] at hi
  exact hi.trans (mul_le_mul_of_nonneg_right (by unfold mass;linarith [le_abs_self (∫u : Space,|profile u|)]) hE)

lemma height_le {δ T Δ : ℝ} (hT : 0<T) (hΔ : T^δ≤Δ) : T≤Δ*T^(1-δ) := by
  calc
    T = T^δ*T^(1-δ) := by rw [←Real.rpow_add hT];simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hΔ (Real.rpow_nonneg hT.le _)

/-- Actual PLUS Fourier cancellation below the explicit physical shell, at every frequency. -/
theorem exists_plus_small (δ B : ℝ) (hδ : 0<δ) : ∃C : ℝ,0<C ∧
    ∀{q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ Y₁ Y₂ X : ℝ),
      1≤T → T^δ≤Δ → Δ^2≤T → 0<Y₁ → 0<Y₂ → 0<X → X<T/(16*Real.pi) →
      ∀ξ : Space,‖𝓕 (AdmissibleShortSpatialIdentity.unit χ T Δ Y₁ Y₂ X) ξ‖≤C*T^(-B) := by
  obtain ⟨C,hC,hc⟩ := AdmissibleShortZeroCoshLocalization.exists_decay δ δ B hδ le_rfl
  refine ⟨mass*C,mul_pos mass_pos hC,?_⟩
  intro q χ T Δ Y₁ Y₂ X hT hΔ hDT hY₁ hY₂ hX hx ξ
  have hT0 : 0<T := by linarith
  have hb (u : Space) (hu : profile u≠0) :
      ‖AdmissibleShortTransform.transform χ false T Δ (Y₁*u 0) (Y₂*(u 1*u 2))
        (4*Real.pi*X*Real.sqrt (u 0*u 1*u 2))‖≤C*T^(-B) := by
    obtain ⟨h0,h0'⟩ := RescaledMinusJets.profile_support hu 0
    obtain ⟨h1,h1'⟩ := RescaledMinusJets.profile_support hu 1
    obtain ⟨h2,h2'⟩ := RescaledMinusJets.profile_support hu 2
    have hs := (sqrt_bounds hu).1
    have hu0 : 0<u 0 := by linarith
    have hu1 : 0<u 1 := by linarith
    have hu2 : 0<u 2 := by linarith
    exact hc χ T Δ _ _ _ hT hΔ hDT (by positivity) (by positivity) (by positivity)
      ((small_argument hT0 hX hx hu).le.trans (height_le hT0 hΔ))
  exact (fourier_bound _ (by positivity) hb ξ).trans_eq (by ring)

/-- Actual MINUS Fourier cancellation on both sides of the explicit physical shell. -/
theorem exists_minus_outside (δ B : ℝ) (hδ : 0<δ) : ∃C : ℝ,0<C ∧
    ∀{q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ Y₁ Y₂ X : ℝ),
      1≤T → T^δ≤Δ → Δ^2≤T → 0<Y₁ → 0<Y₂ → 0<X → (X<T/(16*Real.pi) ∨ 4*T<X) →
      ∀ξ : Space,‖𝓕 (AdmissibleShortMinusSpatialIdentity.unit χ T Δ Y₁ Y₂ X) ξ‖≤C*T^(-B) := by
  obtain ⟨C,hC,hc⟩ := AdmissibleShortZeroSinhLocalization.exists_actual_decay δ B hδ
  refine ⟨mass*C,mul_pos mass_pos hC,?_⟩
  intro q χ T Δ Y₁ Y₂ X hT hΔ hDT hY₁ hY₂ hX hx ξ
  have hT0 : 0<T := by linarith
  have hb (u : Space) (hu : profile u≠0) :
      ‖AdmissibleShortTransform.transform χ true T Δ (Y₁*u 0) (Y₂*(u 1*u 2))
        (4*Real.pi*X*Real.sqrt (u 0*u 1*u 2))‖≤C*T^(-B) := by
    obtain ⟨h0,h0'⟩ := RescaledMinusJets.profile_support hu 0
    obtain ⟨h1,h1'⟩ := RescaledMinusJets.profile_support hu 1
    obtain ⟨h2,h2'⟩ := RescaledMinusJets.profile_support hu 2
    have hs := (sqrt_bounds hu).1
    have hu0 : 0<u 0 := by linarith
    have hu1 : 0<u 1 := by linarith
    have hu2 : 0<u 2 := by linarith
    apply hc χ T Δ _ _ _ hT hΔ hDT (by positivity) (by positivity) (by positivity)
    exact hx.elim (fun h=>Or.inl (small_argument hT0 hX h hu)) (fun h=>Or.inr (large_argument hT0 h hu))
  exact (fourier_bound _ (by positivity) hb ξ).trans_eq (by ring)

end DirichletWeylBound.AdmissibleShortZeroSupport
