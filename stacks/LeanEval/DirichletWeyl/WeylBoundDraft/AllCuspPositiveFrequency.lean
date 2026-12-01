module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspSchwartzExtension

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspPositiveFrequency
open Classical Complex MeasureTheory AllCuspLogPackets SchwartzAngularEnergy
open AllCuspWeightedMatrix AllCuspSchwartzSynthesis
open scoped ComplexConjugate FourierTransform
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma inner_reflected (i j : SingularCusp χ) (g h : SchwartzMap ℝ ℂ) :
    inner ℂ (operator χ i j (SchwartzWeightedL2.value g)) (SchwartzWeightedL2.value h)=
      ∫ t,transform h t*conj (transform g (-t))*AllCuspBoundaryMatrix.matrix χ t i j := by
  rw [inner_operator]
  apply integral_congr_ae
  filter_upwards [SchwartzWeightedL2.value_ae h,
    (Measure.measurePreserving_neg (volume:Measure ℝ)).quasiMeasurePreserving.ae
      (SchwartzWeightedL2.value_ae g)] with t hh hg
  rw [hh,hg,SchwartzWeightedL2.function,SchwartzWeightedL2.function,map_mul,conj_ofReal]
  simp only [SchwartzWeightedL2.weight,denominator,abs_neg,Complex.ofReal_pow]
  have hn : ((1+|t|:ℝ):ℂ)≠0 := ofReal_ne_zero.mpr (by positivity)
  field_simp

lemma inner_diagonal (g h : SchwartzMap ℝ ℂ) :
    inner ℂ (diagonalOperator (SchwartzWeightedL2.value g)) (SchwartzWeightedL2.value h)=
      ∫ t,transform h t*conj (transform g t) := by
  rw [inner_diagonalOperator]
  apply integral_congr_ae
  filter_upwards [SchwartzWeightedL2.value_ae h,SchwartzWeightedL2.value_ae g] with t hh hg
  rw [hh,hg,SchwartzWeightedL2.function,SchwartzWeightedL2.function,map_mul,conj_ofReal]
  simp only [SchwartzWeightedL2.weight,denominator,Complex.ofReal_pow]
  have hn : ((1+|t|:ℝ):ℂ)≠0 := ofReal_ne_zero.mpr (by positivity)
  field_simp

/-- Positive angular frequency support, imposed on genuine Schwartz logarithmic seeds. -/
def Positive (g : SchwartzMap ℝ ℂ) : Prop := ∀ t : ℝ, t≤0 → transform g t=0

lemma reflected_zero (i j : SingularCusp χ) (g h : SchwartzMap ℝ ℂ)
    (hg : Positive g) (hh : Positive h) :
    inner ℂ (operator χ i j (SchwartzWeightedL2.value g)) (SchwartzWeightedL2.value h)=0 := by
  rw [inner_reflected]
  have he (t : ℝ) : transform h t*conj (transform g (-t))*AllCuspBoundaryMatrix.matrix χ t i j=0 := by
    by_cases ht : t≤0
    · rw [hh t ht,zero_mul,zero_mul]
    · rw [hg (-t) (by linarith),map_zero,mul_zero,zero_mul]
  simp only [he,integral_zero]

/-- Original full-index wave Gram for genuine positive-frequency Schwartz seeds. -/
lemma wave_gram_positive (hχ : χ^2≠1) (g h : SingularCusp χ→SchwartzMap ℝ ℂ)
    (hg : ∀ i, Positive (g i)) (hh : ∀ i, Positive (h i)) :
    inner ℂ (wave χ g) (wave χ h)=
      (2*Real.pi)⁻¹ • ∑ i,∫ t,transform (h i) t*conj (transform (g i) t) := by
  rw [wave_gram χ hχ,form]
  simp only [data,reflected_zero χ _ _ _ _ (hg _) (hh _),
    Finset.sum_const_zero,add_zero,inner_diagonal]

lemma angular_parseval (g h : SchwartzMap ℝ ℂ) :
    (2*Real.pi)⁻¹ • (∫ t,transform h t*conj (transform g t))=
      inner ℂ (g.toLp 2 volume) (h.toLp 2 volume) := by
  have hp : (∫ t,(𝓕 h) t*conj ((𝓕 g) t))=∫ x,h x*conj (g x) := by
    simpa only [RCLike.inner_apply,mul_comm] using SchwartzMap.integral_inner_fourier_fourier g h
  have he : (∫ t,transform h t*conj (transform g t))=
      |2*Real.pi| • ∫ t,(𝓕 h) t*conj ((𝓕 g) t) :=
    Measure.integral_comp_div (fun t=>(𝓕 h) t*conj ((𝓕 g) t)) (2*Real.pi)
  rw [he,abs_of_pos (by positivity : (0:ℝ)<2*Real.pi),smul_smul,
    inv_mul_cancel₀ (by positivity : (2*Real.pi:ℝ)≠0),one_smul,hp]
  rw [SchwartzMap.inner_toL2_toL2_eq g h volume]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun t=>by simp only [RCLike.inner_apply,mul_comm])

/-- Positive-frequency synthesis preserves the original full sum of logarithmic L2 inner products. -/
lemma wave_inner (hχ : χ^2≠1) (g h : SingularCusp χ→SchwartzMap ℝ ℂ)
    (hg : ∀ i, Positive (g i)) (hh : ∀ i, Positive (h i)) :
    inner ℂ (wave χ g) (wave χ h)=∑ i,inner ℂ ((g i).toLp 2 volume) ((h i).toLp 2 volume) := by
  rw [wave_gram_positive χ hχ g h hg hh,Finset.smul_sum]
  simp only [angular_parseval]

lemma wave_norm_sq (hχ : χ^2≠1) (g : SingularCusp χ→SchwartzMap ℝ ℂ)
    (hg : ∀ i, Positive (g i)) :
    ‖wave χ g‖^2=∑ i,‖(g i).toLp 2 volume‖^2 := by
  rw [norm_sq_eq_re_inner (𝕜:=ℂ),wave_inner χ hχ g g hg hg,map_sum]
  exact Finset.sum_congr rfl (fun i _=> (norm_sq_eq_re_inner (𝕜:=ℂ) _).symm)

end DirichletWeylBound.AllCuspPositiveFrequency
