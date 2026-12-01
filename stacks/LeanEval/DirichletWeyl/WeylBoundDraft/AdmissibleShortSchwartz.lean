module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PositiveAxisSchwartz
public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortRootIJet
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSmooth
public import LeanEval.DirichletWeyl.WeylBoundDraft.LogSchwartzSeed
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalKLAdmissibleShort

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortSchwartz
open Complex Set MeasureTheory
open scoped Topology ContDiff SchwartzMap

lemma small {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) (k : ℕ) :
    ∃ C : ℝ,0≤C ∧ ∀x : ℝ,0<x → x≤1 →
      x^k*‖iteratedDeriv k (AdmissibleShortSynthesis.seed T Δ) x‖≤C*x^(5/4:ℝ) := by
  obtain ⟨C,hC,hb⟩ := ShortRootIJet.exists_small_derivative_bound hΔ hT k
  exact ⟨C,hC.le,hb⟩

lemma large {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) (k : ℕ) :
    ∃ C : ℝ,0≤C ∧ ∀x : ℝ,0<x →
      x^k*‖iteratedDeriv k (AdmissibleShortSynthesis.seed T Δ) x‖≤C*x^(-(1/2:ℝ)) := by
  obtain ⟨C,hC,hb⟩ := AdmissibleShortSmooth.exists_large_derivative_bound hΔ hT k
  exact ⟨C,hC.le,hb⟩

/-- The actual inverse seed, on logarithmic scale, is a Schwartz map. -/
def profile (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) : 𝓢(ℝ,ℂ) :=
  PositiveAxisSchwartz.profile (AdmissibleShortSmooth.smooth_seed hΔ hT) (small hΔ hT) (large hΔ hT)

lemma profile_apply {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) (r : ℝ) :
    profile T Δ hΔ hT r=AdmissibleShortSynthesis.seed T Δ (Real.exp r) :=
  PositiveAxisSchwartz.profile_apply _ _ _ r

/-- The literal original normalization is a translation in logarithmic scale. -/
def scaledProfile (c T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) : 𝓢(ℝ,ℂ) :=
  (profile T Δ hΔ hT).compSubConstCLM ℂ (-Real.log c)

lemma scaledProfile_apply {c T Δ : ℝ} (hc : 0<c) (hΔ : 1≤Δ) (hT : Δ^2≤T) (r : ℝ) :
    scaledProfile c T Δ hΔ hT r=AdmissibleShortSynthesis.seed T Δ (c*Real.exp r) := by
  rw [scaledProfile,SchwartzMap.compSubConstCLM_apply,sub_neg_eq_add,profile_apply,
    Real.exp_add,Real.exp_log hc,mul_comm]

lemma original_profile {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) :
    (scaledProfile (2*Real.pi) T Δ hΔ hT : ℝ→ℂ)=OriginalKLAdmissibleShort.profile T Δ := by
  funext r
  exact scaledProfile_apply (by positivity) hΔ hT r

lemma original_seed {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) :
    OriginalKLAdmissibleShort.seed T Δ=
      LogSchwartzSeed.seed (scaledProfile (2*Real.pi) T Δ hΔ hT) := by
  funext y
  by_cases hy : 0<y
  · rw [OriginalKLAdmissibleShort.seed_eq T Δ hy,LogSchwartzSeed.seed]
    rw [original_profile]
  · simp [OriginalKLAdmissibleShort.seed,PoincareKLSeed.seed,LogSchwartzSeed.seed,
      Real.sqrt_eq_zero_of_nonpos (le_of_not_gt hy)]

lemma original_smooth {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) :
    ContDiff ℝ ∞ (OriginalKLAdmissibleShort.profile T Δ) := by
  rw [←original_profile hΔ hT]
  exact (scaledProfile (2*Real.pi) T Δ hΔ hT).smooth ⊤

lemma original_derivative_decay {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) (N k : ℕ) :
    ∃ C : ℝ,0<C ∧ ∀r : ℝ,|r|^N*‖iteratedDeriv k (OriginalKLAdmissibleShort.profile T Δ) r‖≤C := by
  rw [←original_profile hΔ hT]
  simpa only [Real.norm_eq_abs,norm_iteratedFDeriv_eq_norm_iteratedDeriv] using
    (scaledProfile (2*Real.pi) T Δ hΔ hT).decay N k

end DirichletWeylBound.AdmissibleShortSchwartz
