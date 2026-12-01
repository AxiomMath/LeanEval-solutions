module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspBoundaryPolynomial
public import LeanEval.DirichletWeyl.WeylBoundDraft.SchwartzWeightedL2
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundedL2Multiplier

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspWeightedMatrix
open Classical Complex MeasureTheory AllCuspLogPackets SchwartzWeightedL2
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

def bound : ℝ := (AllCuspBoundaryPolynomial.exists_matrix_bound χ).choose
lemma bound_pos : 0<bound χ := (AllCuspBoundaryPolynomial.exists_matrix_bound χ).choose_spec.1
lemma bound_entry (t : ℝ) (i j : SingularCusp χ) :
    ‖AllCuspBoundaryMatrix.matrix χ t i j‖≤bound χ*(1+|t|)^15 :=
  (AllCuspBoundaryPolynomial.exists_matrix_bound χ).choose_spec.2 t i j

def denominator (t : ℝ) : ℝ := (1+|t|)^16
lemma denominator_pos (t : ℝ) : 0<denominator t := by unfold denominator; positivity
lemma denominator_ge_one (t : ℝ) : 1≤denominator t := one_le_pow₀ (by linarith [abs_nonneg t])

def normalized (i j : SingularCusp χ) (t : ℝ) : ℂ :=
  conj (AllCuspBoundaryMatrix.matrix χ t i j)/(denominator t:ℂ)

lemma continuous_normalized (i j : SingularCusp χ) : Continuous (normalized χ i j) := by
  exact ((AllCuspBoundaryPolynomial.continuous_entry χ i j).star).div
    (by unfold denominator; fun_prop) (fun t=>ofReal_ne_zero.mpr (denominator_pos t).ne')

lemma norm_normalized (i j : SingularCusp χ) (t : ℝ) : ‖normalized χ i j t‖≤bound χ := by
  rw [normalized,norm_div,norm_conj,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (denominator_pos t)]
  apply (div_le_iff₀ (denominator_pos t)).mpr
  exact (bound_entry χ t i j).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by linarith [abs_nonneg t]) (by norm_num : (15:ℕ)≤16)) (bound_pos χ).le)

/-- Genuine frequency reflection on the original Lebesgue L2 classes. -/
def reflection : H→ₗᵢ[ℂ] H :=
  Lp.compMeasurePreservingₗᵢ ℂ Neg.neg (Measure.measurePreserving_neg (volume:Measure ℝ))

lemma reflection_ae (F : H) : (reflection F : ℝ→ℂ)=ᵐ[volume] fun t=>F (-t) :=
  Lp.coeFn_compMeasurePreserving F (Measure.measurePreserving_neg (volume:Measure ℝ))

/-- The actual matrix entry divided by the two Fourier weights, followed by reflection. -/
def operator (i j : SingularCusp χ) : H→L[ℂ] H :=
  (BoundedL2Multiplier.operator volume (normalized χ i j)
    (continuous_normalized χ i j).aestronglyMeasurable (bound_pos χ).le (norm_normalized χ i j)).comp
      reflection.toContinuousLinearMap

lemma operator_ae (i j : SingularCusp χ) (F : H) : (operator χ i j F : ℝ→ℂ)=ᵐ[volume]
    fun t=>normalized χ i j t*F (-t) := by
  filter_upwards [BoundedL2Multiplier.operator_ae volume (normalized χ i j)
    (continuous_normalized χ i j).aestronglyMeasurable (bound_pos χ).le (norm_normalized χ i j)
    (reflection F),reflection_ae F] with t ht hr
  exact ht.trans (congrArg (normalized χ i j t*·) hr)

lemma inner_operator (i j : SingularCusp χ) (F G : H) :
    inner ℂ (operator χ i j F) G=∫ t,
      G t*conj (F (-t))*AllCuspBoundaryMatrix.matrix χ t i j/(denominator t:ℂ) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [operator_ae χ i j F] with t ht
  rw [ht,RCLike.inner_apply,normalized,map_mul,map_div₀,conj_conj,conj_ofReal]
  ring

lemma continuous_inverse_denominator : Continuous (fun t : ℝ=>(denominator t:ℂ)⁻¹) := by
  apply Continuous.inv₀ (by unfold denominator; fun_prop)
  intro t
  exact ofReal_ne_zero.mpr (denominator_pos t).ne'

lemma norm_inverse_denominator (t : ℝ) : ‖(denominator t:ℂ)⁻¹‖≤1 := by
  rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (denominator_pos t)]
  exact inv_le_one_of_one_le₀ (denominator_ge_one t)

def diagonalOperator : H→L[ℂ] H :=
  BoundedL2Multiplier.operator volume (fun t : ℝ=>(denominator t:ℂ)⁻¹)
    continuous_inverse_denominator.aestronglyMeasurable zero_le_one norm_inverse_denominator

lemma inner_diagonalOperator (F G : H) : inner ℂ (diagonalOperator F) G=
    ∫ t,G t*conj (F t)/(denominator t:ℂ) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [BoundedL2Multiplier.operator_ae volume (fun t : ℝ=>(denominator t:ℂ)⁻¹)
    continuous_inverse_denominator.aestronglyMeasurable zero_le_one norm_inverse_denominator F] with t ht
  change (diagonalOperator F : ℝ→ℂ) t=(denominator t:ℂ)⁻¹*F t at ht
  rw [ht,RCLike.inner_apply,map_mul,map_inv₀,conj_ofReal]
  ring

/-- A genuine continuous matrix form on weighted Fourier L2 data, using the original entries. -/
def form (F G : SingularCusp χ→H) : ℂ :=
  (∑ i,inner ℂ (diagonalOperator (F i)) (G i))+
    ∑ i,∑ j,inner ℂ (operator χ i j (F i)) (G j)

lemma continuous_form : Continuous (fun p : (SingularCusp χ→H)×(SingularCusp χ→H)=>form χ p.1 p.2) := by
  unfold form
  fun_prop

lemma form_zero_zero : form χ 0 0=0 := by
  simp only [form,Pi.zero_apply,map_zero,inner_zero_left,Finset.sum_const_zero,add_zero]

end DirichletWeylBound.AllCuspWeightedMatrix
