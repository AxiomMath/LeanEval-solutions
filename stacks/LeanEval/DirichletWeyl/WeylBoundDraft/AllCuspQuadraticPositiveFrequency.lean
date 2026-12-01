module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspQuadraticSchwartzExtension
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspPositiveFrequency

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspQuadraticPositiveFrequency
open Classical Complex MeasureTheory AllCuspLogPackets SchwartzAngularEnergy
open AllCuspWeightedMatrix AllCuspSchwartzSynthesis AllCuspQuadraticSchwartzSynthesis
open AllCuspPositiveFrequency
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- Original full-index wave Gram for genuine positive-frequency Schwartz seeds. -/
lemma wave_gram_positive (hχ : χ^2=1) (g h : SingularCusp χ→SchwartzMap ℝ ℂ)
    (hg : ∀ i, Positive (g i)) (hh : ∀ i, Positive (h i)) :
    inner ℂ (AllCuspQuadraticSchwartzSynthesis.wave χ g) (AllCuspQuadraticSchwartzSynthesis.wave χ h)=
      (2*Real.pi)⁻¹ • ∑ i,∫ t,transform (h i) t*conj (transform (g i) t) := by
  rw [AllCuspQuadraticSchwartzSynthesis.wave_gram χ hχ,form]
  simp only [data,reflected_zero χ _ _ _ _ (hg _) (hh _),
    Finset.sum_const_zero,add_zero,inner_diagonal]

/-- Positive-frequency synthesis preserves the original full sum of logarithmic L2 inner products. -/
lemma wave_inner (hχ : χ^2=1) (g h : SingularCusp χ→SchwartzMap ℝ ℂ)
    (hg : ∀ i, Positive (g i)) (hh : ∀ i, Positive (h i)) :
    inner ℂ (AllCuspQuadraticSchwartzSynthesis.wave χ g) (AllCuspQuadraticSchwartzSynthesis.wave χ h)=∑ i,inner ℂ ((g i).toLp 2 volume) ((h i).toLp 2 volume) := by
  rw [wave_gram_positive χ hχ g h hg hh,Finset.smul_sum]
  simp only [angular_parseval]

lemma wave_norm_sq (hχ : χ^2=1) (g : SingularCusp χ→SchwartzMap ℝ ℂ)
    (hg : ∀ i, Positive (g i)) :
    ‖AllCuspQuadraticSchwartzSynthesis.wave χ g‖^2=∑ i,‖(g i).toLp 2 volume‖^2 := by
  rw [norm_sq_eq_re_inner (𝕜:=ℂ),wave_inner χ hχ g g hg hg,map_sum]
  exact Finset.sum_congr rfl (fun i _=> (norm_sq_eq_re_inner (𝕜:=ℂ) _).symm)

end DirichletWeylBound.AllCuspQuadraticPositiveFrequency
