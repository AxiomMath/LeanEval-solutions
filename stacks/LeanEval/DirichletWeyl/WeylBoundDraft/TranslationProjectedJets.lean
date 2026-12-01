module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactJetBounds
public import Mathlib.Analysis.Calculus.ContDiff.Operations

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Set
open scoped ContDiff
namespace DirichletWeylBound.TranslationProjectedJets
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A constant change under translation does not change positive-order full derivatives. -/
lemma jets_eq {F : E → G} (hF : ContDiff ℝ ∞ F) (z : E) (b : G)
    (he : ∀ y, F (y+z)=F y+b) {n : ℕ} (hn : n≠0) (x : E) :
    iteratedFDeriv ℝ n F (x+z)=iteratedFDeriv ℝ n F x := by
  rw [← iteratedFDeriv_comp_add_right]
  simp_rw [he]
  have hc : ContDiff ℝ ∞ (fun _ : E => b) := contDiff_const
  rw [fun_iteratedFDeriv_add_apply (hF.contDiffAt.of_le (by simp))
    (hc.contDiffAt.of_le (by simp)),iteratedFDeriv_const_of_ne hn]
  simp only [Pi.zero_apply,add_zero]

/-- Uniform projected-compact bounds for genuine positive-order jets, despite unbounded affine free coordinates. -/
theorem exists_positive_bound {F : E → G} (hF : ContDiff ℝ ∞ F) {K : Set E} (hK : IsCompact K)
    (project shift : E → E) (offset : E → G) (hdecomp : ∀ x, project x+shift x=x)
    (he : ∀ x y, F (y+shift x)=F y+offset x) (N : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ n, 1 ≤ n → n ≤ N → ∀ x, project x∈K →
      ‖iteratedFDeriv ℝ n F x‖ ≤ D^n := by
  obtain ⟨D,hD,hb⟩ := CompactJetBounds.exists_jet_bound hF hK N
  refine ⟨D,hD,?_⟩
  intro n hn hnN x hx
  have hj := jets_eq hF (shift x) (offset x) (he x) (by omega : n≠0) (project x)
  rw [hdecomp] at hj
  rw [hj]
  exact (hb n hnN (project x) hx).trans (by simpa only [pow_one] using pow_le_pow_right₀ hD hn)

/-- Translation-invariant functions retain even their zeroth-order bound on a compact projection. -/
theorem exists_invariant_bound {F : E → G} (hF : ContDiff ℝ ∞ F) {K : Set E} (hK : IsCompact K)
    (project shift : E → E) (hdecomp : ∀ x, project x+shift x=x)
    (he : ∀ x y, F (y+shift x)=F y) (N : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ n ≤ N, ∀ x, project x∈K → ‖iteratedFDeriv ℝ n F x‖ ≤ D := by
  obtain ⟨D,hD,hb⟩ := CompactJetBounds.exists_jet_bound hF hK N
  refine ⟨D,hD,?_⟩
  intro n hn x hx
  have hj : iteratedFDeriv ℝ n F x=iteratedFDeriv ℝ n F (project x) := by
    conv_lhs => rw [← hdecomp x]
    rw [← iteratedFDeriv_comp_add_right]
    simp_rw [he]
  rw [hj]
  exact hb n hn (project x) hx

end DirichletWeylBound.TranslationProjectedJets
