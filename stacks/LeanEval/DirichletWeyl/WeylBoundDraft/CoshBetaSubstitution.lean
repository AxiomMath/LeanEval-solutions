module
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.MeasureTheory.Function.JacobianOneDim

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.CoshBetaSubstitution
open MeasureTheory Set

/-- The actual sigmoid substitution onto the beta interval. -/
def point (u : ℝ) : ℝ := Real.sigmoid (2*u)

/-- Its positive real Jacobian. -/
def weight (u : ℝ) : ℝ := 2*point u*(1-point u)

lemma point_pos (u : ℝ) : 0<point u := Real.sigmoid_pos _
lemma point_lt_one (u : ℝ) : point u<1 := Real.sigmoid_lt_one _

lemma weight_pos (u : ℝ) : 0<weight u := by
  unfold weight
  exact mul_pos (mul_pos (by norm_num) (point_pos u)) (sub_pos.mpr (point_lt_one u))

lemma hasDerivAt (u : ℝ) : HasDerivAt point (weight u) u := by
  refine ((Real.hasDerivAt_sigmoid (2*u)).comp u ((hasDerivAt_id u).const_mul 2)).congr_deriv ?_
  simp only [weight, point]
  ring

lemma injective : Function.Injective point := by
  intro u v h
  have hh : 2*u=2*v := Real.sigmoid_injective h
  linarith

lemma range_point : range point=Ioo 0 1 := by
  ext t
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨point_pos u,point_lt_one u⟩
  · intro ht
    obtain ⟨v,hv⟩ := show t∈range Real.sigmoid by rwa [Real.range_sigmoid]
    exact ⟨v/2,by simpa only [point,show 2*(v/2)=v by ring] using hv⟩

/-- Exact Bochner integrability transfer with the genuine derivative and image interval. -/
lemma integrable_iff (g : ℝ → ℂ) :
    IntegrableOn g (Ioo 0 1) ↔ Integrable (fun u : ℝ => (weight u:ℂ)*g (point u)) := by
  have h := integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
    (fun u (_ : u∈(univ : Set ℝ)) => (hasDerivAt u).hasDerivWithinAt) injective.injOn g
  simpa only [image_univ,range_point,integrableOn_univ,abs_of_pos (weight_pos _),Complex.real_smul] using h

/-- Exact nonlinear substitution, without an assumed change-of-variables identity. -/
lemma integral (g : ℝ → ℂ) :
    (∫ t : ℝ in Ioo 0 1, g t)=∫ u : ℝ, (weight u:ℂ)*g (point u) := by
  have h := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun u (_ : u∈(univ : Set ℝ)) => (hasDerivAt u).hasDerivWithinAt) injective.injOn g
  simpa only [image_univ,range_point,setIntegral_univ,abs_of_pos (weight_pos _),Complex.real_smul] using h

end DirichletWeylBound.CoshBetaSubstitution
