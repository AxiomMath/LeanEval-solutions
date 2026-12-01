module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AFEWeightedShortIJet
public import LeanEval.DirichletWeyl.WeylBoundDraft.AFEWeightedShortSmooth
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalKLAFEWeightedShort

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AFEWeightedShortSchwartz
open Complex Set MeasureTheory
open scoped Topology ContDiff SchwartzMap

variable {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1≤j) (ξ : ℝ) (hξ : 0<ξ)

include hj hξ in
lemma small {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) (k : ℕ) :
    ∃ C : ℝ,0≤C ∧ ∀x : ℝ,0<x → x≤1 →
      x^k*‖iteratedDeriv k (AFEWeightedShortSynthesis.seed T Δ χ j ξ) x‖≤C*x^(5/4:ℝ) := by
  obtain ⟨C,hC,hb⟩ := AFEWeightedShortIJet.exists_small_derivative_bound χ j hj ξ hξ hΔ hT k
  exact ⟨C,hC.le,hb⟩

include hj hξ in
lemma large {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) (k : ℕ) :
    ∃ C : ℝ,0≤C ∧ ∀x : ℝ,0<x →
      x^k*‖iteratedDeriv k (AFEWeightedShortSynthesis.seed T Δ χ j ξ) x‖≤C*x^(-(1/2:ℝ)) := by
  obtain ⟨C,hC,hb⟩ := AFEWeightedShortSmooth.exists_large_derivative_bound χ j hj ξ hξ hΔ hT k
  exact ⟨C,hC.le,hb⟩

/-- The actual inverse seed, on logarithmic scale, is a Schwartz map. -/
def profile (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1≤j) (ξ : ℝ) (hξ : 0<ξ) : 𝓢(ℝ,ℂ) :=
  PositiveAxisSchwartz.profile (AFEWeightedShortSmooth.smooth_seed χ j hj ξ hξ hΔ hT) (small χ j hj ξ hξ hΔ hT) (large χ j hj ξ hξ hΔ hT)

include hj hξ in
lemma profile_apply {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) (r : ℝ) :
    profile T Δ hΔ hT χ j hj ξ hξ r=AFEWeightedShortSynthesis.seed T Δ χ j ξ (Real.exp r) :=
  PositiveAxisSchwartz.profile_apply _ _ _ r

/-- The literal original normalization is a translation in logarithmic scale. -/
def scaledProfile (c T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1≤j) (ξ : ℝ) (hξ : 0<ξ) : 𝓢(ℝ,ℂ) :=
  (profile T Δ hΔ hT χ j hj ξ hξ).compSubConstCLM ℂ (-Real.log c)

include hj hξ in
lemma scaledProfile_apply {c T Δ : ℝ} (hc : 0<c) (hΔ : 1≤Δ) (hT : Δ^2≤T) (r : ℝ) :
    scaledProfile c T Δ hΔ hT χ j hj ξ hξ r=AFEWeightedShortSynthesis.seed T Δ χ j ξ (c*Real.exp r) := by
  rw [scaledProfile,SchwartzMap.compSubConstCLM_apply,sub_neg_eq_add,profile_apply χ j hj ξ hξ,
    Real.exp_add,Real.exp_log hc,mul_comm]

include hj hξ in
lemma original_profile {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) :
    (scaledProfile (2*Real.pi) T Δ hΔ hT χ j hj ξ hξ : ℝ→ℂ)=OriginalKLAFEWeightedShort.profile T Δ χ j ξ := by
  funext r
  exact scaledProfile_apply χ j hj ξ hξ (by positivity) hΔ hT r

include hj hξ in
lemma original_seed {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) :
    OriginalKLAFEWeightedShort.seed T Δ χ j ξ=
      LogSchwartzSeed.seed (scaledProfile (2*Real.pi) T Δ hΔ hT χ j hj ξ hξ) := by
  funext y
  by_cases hy : 0<y
  · rw [OriginalKLAFEWeightedShort.seed_eq χ j ξ T Δ hy,LogSchwartzSeed.seed]
    rw [original_profile χ j hj ξ hξ]
  · simp [OriginalKLAFEWeightedShort.seed,PoincareKLSeed.seed,LogSchwartzSeed.seed,
      Real.sqrt_eq_zero_of_nonpos (le_of_not_gt hy)]

include hj hξ in
lemma original_smooth {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) :
    ContDiff ℝ ∞ (OriginalKLAFEWeightedShort.profile T Δ χ j ξ) := by
  rw [←original_profile χ j hj ξ hξ hΔ hT]
  exact (scaledProfile (2*Real.pi) T Δ hΔ hT χ j hj ξ hξ).smooth ⊤

include hj hξ in
lemma original_derivative_decay {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) (N k : ℕ) :
    ∃ C : ℝ,0<C ∧ ∀r : ℝ,|r|^N*‖iteratedDeriv k (OriginalKLAFEWeightedShort.profile T Δ χ j ξ) r‖≤C := by
  rw [←original_profile χ j hj ξ hξ hΔ hT]
  simpa only [Real.norm_eq_abs,norm_iteratedFDeriv_eq_norm_iteratedDeriv] using
    (scaledProfile (2*Real.pi) T Δ hΔ hT χ j hj ξ hξ).decay N k

end DirichletWeylBound.AFEWeightedShortSchwartz
