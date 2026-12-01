module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspPositiveL2Projection

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspNegativeSchwartz
open Classical Complex MeasureTheory AllCuspLogPackets SchwartzAngularEnergy
open AllCuspWeightedMatrix AllCuspSchwartzSynthesis AllCuspPositiveFrequency
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- Genuine negative angular-frequency support for an original Schwartz logarithmic seed. -/
def Negative (g : SchwartzMap ℝ ℂ) : Prop := ∀ t : ℝ,0≤t → transform g t=0

lemma reflected_zero (i j : SingularCusp χ) (g h : SchwartzMap ℝ ℂ)
    (hg : Negative g) (hh : Negative h) :
    inner ℂ (operator χ i j (SchwartzWeightedL2.value g)) (SchwartzWeightedL2.value h)=0 := by
  rw [AllCuspPositiveFrequency.inner_reflected]
  have he (t : ℝ) : transform h t*conj (transform g (-t))*AllCuspBoundaryMatrix.matrix χ t i j=0 := by
    by_cases ht : 0≤t
    · rw [hh t ht,zero_mul,zero_mul]
    · rw [hg (-t) (by linarith),map_zero,mul_zero,zero_mul]
  simp only [he,integral_zero]

lemma wave_gram_negative (hχ : χ^2≠1) (g h : SingularCusp χ→SchwartzMap ℝ ℂ)
    (hg : ∀ i,Negative (g i)) (hh : ∀ i,Negative (h i)) :
    inner ℂ (wave χ g) (wave χ h)=
      (2*Real.pi)⁻¹ • ∑ i,∫ t,transform (h i) t*conj (transform (g i) t) := by
  rw [wave_gram χ hχ,form]
  simp only [data,reflected_zero χ _ _ _ _ (hg _) (hh _),
    Finset.sum_const_zero,add_zero,AllCuspPositiveFrequency.inner_diagonal]

lemma wave_inner (hχ : χ^2≠1) (g h : SingularCusp χ→SchwartzMap ℝ ℂ)
    (hg : ∀ i,Negative (g i)) (hh : ∀ i,Negative (h i)) :
    inner ℂ (wave χ g) (wave χ h)=∑ i,inner ℂ ((g i).toLp 2 volume) ((h i).toLp 2 volume) := by
  rw [wave_gram_negative χ hχ g h hg hh,Finset.smul_sum]
  simp only [angular_parseval]

lemma wave_norm_sq (hχ : χ^2≠1) (g : SingularCusp χ→SchwartzMap ℝ ℂ)
    (hg : ∀ i,Negative (g i)) :
    ‖wave χ g‖^2=∑ i,‖(g i).toLp 2 volume‖^2 := by
  rw [norm_sq_eq_re_inner (𝕜:=ℂ),wave_inner χ hχ g g hg hg,map_sum]
  exact Finset.sum_congr rfl (fun i _=>(norm_sq_eq_re_inner (𝕜:=ℂ) _).symm)

lemma diagonal_cross_zero (g h : SchwartzMap ℝ ℂ) (hg : Positive g) (hh : Negative h) :
    inner ℂ (diagonalOperator (SchwartzWeightedL2.value g)) (SchwartzWeightedL2.value h)=0 := by
  rw [AllCuspPositiveFrequency.inner_diagonal]
  have he (t : ℝ) : transform h t*conj (transform g t)=0 := by
    by_cases ht : t≤0
    · rw [hg t ht,map_zero,mul_zero]
    · rw [hh t (by linarith),zero_mul]
  simp only [he,integral_zero]

end DirichletWeylBound.AllCuspNegativeSchwartz
