module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspScatteringContraction

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspScatteringMultiplier
open Classical Complex MeasureTheory AllCuspLogPackets AllCuspScatteringContraction
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- A bounded frequency cutoff of the actual scattering entry. -/
def weight (n : ℕ) (i j : SingularCusp χ) (t : ℝ) : ℂ :=
  if |t|≤n then AllCuspBoundaryMatrix.matrix χ (-t) i j else 0

lemma measurable_weight (n : ℕ) (i j : SingularCusp χ) : Measurable (weight χ n i j) := by
  apply Measurable.ite (isClosed_le continuous_abs continuous_const).measurableSet
  · exact ((AllCuspBoundaryPolynomial.continuous_entry χ i j).comp continuous_neg).measurable
  · exact measurable_const

lemma norm_weight (n : ℕ) (i j : SingularCusp χ) (t : ℝ) :
    ‖weight χ n i j t‖≤AllCuspWeightedMatrix.bound χ*(1+n)^15 := by
  unfold weight
  split_ifs with ht
  · apply (AllCuspWeightedMatrix.bound_entry χ (-t) i j).trans
    rw [abs_neg]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 15)
      (AllCuspWeightedMatrix.bound_pos χ).le
  · simp only [norm_zero]
    exact mul_nonneg (AllCuspWeightedMatrix.bound_pos χ).le (by positivity)

def cutoffWeight (n : ℕ) (t : ℝ) : ℂ := if |t|≤n then 1 else 0

lemma measurable_cutoffWeight (n : ℕ) : Measurable (cutoffWeight n) :=
  Measurable.ite (isClosed_le continuous_abs continuous_const).measurableSet measurable_const measurable_const

lemma norm_cutoffWeight (n : ℕ) (t : ℝ) : ‖cutoffWeight n t‖≤1 := by
  unfold cutoffWeight
  split <;> simp

def cutoff (n : ℕ) : PositiveHalfLineL2.H→L[ℂ] PositiveHalfLineL2.H :=
  BoundedL2Multiplier.operator volume (cutoffWeight n) (measurable_cutoffWeight n).aestronglyMeasurable
    zero_le_one (norm_cutoffWeight n)

def entry (n : ℕ) (i j : SingularCusp χ) : PositiveHalfLineL2.H→L[ℂ] PositiveHalfLineL2.H :=
  BoundedL2Multiplier.operator volume (weight χ n i j) (measurable_weight χ n i j).aestronglyMeasurable
    (mul_nonneg (AllCuspWeightedMatrix.bound_pos χ).le (by positivity)) (norm_weight χ n i j)

lemma cutoff_ae (n : ℕ) (F : PositiveHalfLineL2.H) : (cutoff n F : ℝ→ℂ)=ᵐ[volume]
    fun t=>cutoffWeight n t*F t :=
  BoundedL2Multiplier.operator_ae volume (cutoffWeight n) (measurable_cutoffWeight n).aestronglyMeasurable
    zero_le_one (norm_cutoffWeight n) F

lemma entry_ae (n : ℕ) (i j : SingularCusp χ) (F : PositiveHalfLineL2.H) :
    (entry χ n i j F : ℝ→ℂ)=ᵐ[volume] fun t=>weight χ n i j t*F t :=
  BoundedL2Multiplier.operator_ae volume (weight χ n i j) (measurable_weight χ n i j).aestronglyMeasurable
    (mul_nonneg (AllCuspWeightedMatrix.bound_pos χ).le (by positivity)) (norm_weight χ n i j) F

lemma localized_schwartz (hχ : χ^2≠1) (n : ℕ) (i : SingularCusp χ)
    (g : AllCuspPositiveSchwartzData.seeds χ) :
    cutoff n (operator χ hχ (AllCuspPositiveSchwartzData.data χ g) i).val=
      ∑ j,entry χ n i j (AllCuspPositiveSchwartzData.data χ g j).val := by
  apply Lp.ext
  filter_upwards [cutoff_ae n (operator χ hχ (AllCuspPositiveSchwartzData.data χ g) i).val,
    operator_schwartz_ae χ hχ g i,Lp.coeFn_finsetSum Finset.univ
      (fun j=>entry χ n i j (AllCuspPositiveSchwartzData.data χ g j).val),
    ae_all_iff.mpr (fun j=>entry_ae χ n i j (AllCuspPositiveSchwartzData.data χ g j).val),
    ae_all_iff.mpr (fun j=>AllCuspPositiveSchwartzData.amplitude_ae (g.val j))] with t hc ho hs he hg
  simp only [Finset.sum_apply] at hs
  rw [hc,ho,hs,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [he j,AllCuspPositiveSchwartzData.data_apply,hg j]
  unfold weight cutoffWeight
  split_ifs <;> simp

/-- The cutoff identity passes through actual positive Schwartz density in genuine L2. -/
lemma localized (hχ : χ^2≠1) (n : ℕ) (i : SingularCusp χ) (F : AllCuspPositiveL2Data.H χ) :
    cutoff n (operator χ hχ F i).val=∑ j,entry χ n i j (F j).val := by
  refine (AllCuspPositiveSchwartzData.denseRange_data χ).induction_on
    (p:=fun F=>cutoff n (operator χ hχ F i).val=∑ j,entry χ n i j (F j).val) F
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  exact localized_schwartz χ hχ n i

/-- The completed contraction is literal S(-t) multiplication on every genuine L2 input. -/
lemma operator_ae (hχ : χ^2≠1) (F : AllCuspPositiveL2Data.H χ) (i : SingularCusp χ) :
    ((operator χ hχ F i).val : ℝ→ℂ)=ᵐ[volume]
      fun t=>∑ j,AllCuspBoundaryMatrix.matrix χ (-t) i j*(F j).val t := by
  have ha (n : ℕ) : ∀ᵐ t ∂volume,cutoffWeight n t*(operator χ hχ F i).val t=
      ∑ j,weight χ n i j t*(F j).val t := by
    filter_upwards [cutoff_ae n (operator χ hχ F i).val,
      Lp.coeFn_finsetSum Finset.univ (fun j=>entry χ n i j (F j).val),
      ae_all_iff.mpr (fun j=>entry_ae χ n i j (F j).val)] with t hc hs he
    rw [localized χ hχ n i F] at hc
    simp only [Finset.sum_apply] at hs
    rw [←hc,hs]
    exact Finset.sum_congr rfl (fun j _=>he j)
  filter_upwards [ae_all_iff.mpr ha] with t ht
  obtain ⟨n,hn⟩ := exists_nat_ge |t|
  have H := ht n
  simpa only [cutoffWeight,weight,ite_eq_left hn,one_mul] using H

end DirichletWeylBound.AllCuspScatteringMultiplier
