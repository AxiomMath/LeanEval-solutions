module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspScatteringL2Coefficients

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspCrossedMatrixGram
open Classical Complex MeasureTheory AllCuspLogPackets SchwartzAngularEnergy
open AllCuspNegativeSchwartz AllCuspScatteringL2Coefficients
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma inner_amplitude_term (i j : SingularCusp χ) (g h : SchwartzMap ℝ ℂ) :
    inner ℂ (AllCuspPositiveSchwartzData.amplitude g) (termL2 χ i j h)=
      ∫ t,term χ i j h t*conj (transform g t) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [AllCuspPositiveSchwartzData.amplitude_ae g,termL2_ae χ i j h] with t hg hh
  simp only [hg,hh,RCLike.inner_apply]

lemma reflected_as_coefficient (i j : SingularCusp χ) (g h : SchwartzMap ℝ ℂ) :
    inner ℂ (AllCuspWeightedMatrix.operator χ i j (SchwartzWeightedL2.value g))
      (SchwartzWeightedL2.value h)=
        inner ℂ (AllCuspPositiveSchwartzData.amplitude g) (termL2 χ i j h) := by
  rw [AllCuspPositiveFrequency.inner_reflected,inner_amplitude_term]
  have he := integral_neg_eq_self (fun t : ℝ=>
    transform h t*conj (transform g (-t))*AllCuspBoundaryMatrix.matrix χ t i j)
  rw [←he]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun t=>by simp only [neg_neg,term]; ring)

lemma inner_data (g : AllCuspPositiveSchwartzData.seeds χ)
    (h : SingularCusp χ→SchwartzMap ℝ ℂ) (hh : ∀ j,Negative (h j)) :
    inner ℂ (AllCuspPositiveSchwartzData.data χ g) (data χ h hh)=
      ∑ i,∑ j,inner ℂ (AllCuspPositiveSchwartzData.amplitude (g.val i)) (termL2 χ i j (h j)) := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  change inner ℂ (AllCuspPositiveSchwartzData.amplitude (g.val i)) (data χ h hh i).val=_
  have he : (data χ h hh i).val=∑ j,termL2 χ i j (h j) :=
    map_sum PositiveHalfLineL2.space.subtype _ _
  rw [he,inner_sum]

/-- Exact crossed original Gram, with the literal S(-t)[i,j] matrix action and angular factor. -/
lemma wave_gram (hχ : χ^2≠1) (g : AllCuspPositiveSchwartzData.seeds χ)
    (h : SingularCusp χ→SchwartzMap ℝ ℂ) (hh : ∀ j,Negative (h j)) :
    inner ℂ (AllCuspSchwartzSynthesis.wave χ g.val) (AllCuspSchwartzSynthesis.wave χ h)=
      (2*Real.pi)⁻¹ • inner ℂ (AllCuspPositiveSchwartzData.data χ g) (data χ h hh) := by
  rw [AllCuspSchwartzSynthesis.wave_gram χ hχ,AllCuspWeightedMatrix.form,inner_data]
  simp only [AllCuspSchwartzSynthesis.data,
    diagonal_cross_zero _ _ (g.property _) (hh _),Finset.sum_const_zero,zero_add,
    reflected_as_coefficient]

end DirichletWeylBound.AllCuspCrossedMatrixGram
