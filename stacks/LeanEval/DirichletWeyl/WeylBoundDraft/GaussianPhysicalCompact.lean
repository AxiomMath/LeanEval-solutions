module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GaussianPhysicalChart

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set
open scoped ContDiff
namespace DirichletWeylBound.GaussianPhysicalCompact
open AdmissibleShortFullLogGaussianPhysical

def embed (p : ℝ × (Fin 3 → ℝ)) : Space := WithLp.toLp 2 ![0,p.1,p.2 0,p.2 1,p.2 2,0,0]
def chart (v₀ v₁ : ℝ) (A : Set (Fin 3 → ℝ)) : Set Space := embed '' (Icc v₀ v₁ ×ˢ A)

lemma continuous_embed : Continuous embed := by
  have h : ContDiff ℝ ∞ embed := by
    apply (contDiff_piLp 2).mpr
    intro i
    fin_cases i <;> dsimp [embed] <;> fun_prop
  exact h.continuous

lemma compact_chart (v₀ v₁ : ℝ) {A : Set (Fin 3 → ℝ)} (hA : IsCompact A) :
    IsCompact (chart v₀ v₁ A) :=
  (isCompact_Icc.prod hA).image continuous_embed

lemma project_mem {v₀ v₁ : ℝ} {A : Set (Fin 3 → ℝ)} {x : Space}
    (hv : x 1 ∈ Icc v₀ v₁) (ha : stationary x ∈ A) :
    GaussianPhysicalChart.project x ∈ chart v₀ v₁ A := by
  refine ⟨(x 1,stationary x),⟨hv,ha⟩,?_⟩
  ext i
  fin_cases i <;> simp [embed,GaussianPhysicalChart.project,stationary]

/-- One genuine compact physical chart bounds every chart jet, independently of logX/logY. -/
theorem exists_bound (v₀ v₁ : ℝ) {A : Set (Fin 3 → ℝ)} (hA : IsCompact A) (N : ℕ) :
    ∃D : ℝ,1≤D ∧ ∀Δ,1≤Δ → ∀n,1≤n → n≤N → ∀x : Space,
      x 1 ∈ Icc v₀ v₁ → stationary x ∈ A →
      ‖iteratedFDeriv ℝ n (path Δ) x‖ ≤ (D*Δ)^n := by
  obtain ⟨D,hD,hb⟩ := GaussianPhysicalChart.exists_path_bound (compact_chart v₀ v₁ hA) N
  exact ⟨D,hD,fun Δ hΔ n hn hnN x hv ha => hb Δ hΔ n hn hnN x (project_mem hv ha)⟩

end DirichletWeylBound.GaussianPhysicalCompact
