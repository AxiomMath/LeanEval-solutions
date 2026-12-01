module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TriplePhaseStationaryJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.TriplePhaseStationaryNormalization

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real MeasureTheory Set Filter
open scoped ContDiff FourierTransform
namespace DirichletWeylBound.TriplePhaseStationaryIntegral
open ProductMellin TriplePhaseGeometry TriplePhaseStationaryMap TriplePhaseStationaryCalculus
open TriplePhaseStationaryJacobian TriplePhaseStationaryAmplitude TriplePhaseStationaryJets
open TriplePhaseStationaryNormalization

def integral (s X : ℝ) (a : Param) (f : Vector → ℂ) : ℂ :=
  ∫ u : Vector, f u*Complex.exp (I*((2*Real.pi*X*phase s (fun i => s*a i) u : ℝ) : ℂ))

def cubicFactor (s X : ℝ) (a : Param) : ℂ := Complex.exp (I*((-2*Real.pi*X*s*(a 0*a 1*a 2) : ℝ) : ℂ))

def main (s X : ℝ) (a : Param) (f : Vector → ℂ) : ℂ :=
  cubicFactor s X a*(((2*X)^(-3/2 : ℝ) : ℝ) : ℂ)*Complex.exp (-I*s*Real.pi/4)*
    (jacobian a 0 : ℂ)*f (criticalPoint a)

lemma parameter_positive {a : Param} (ha : a ∈ parameterBox) : ∀ i, 0<a i := by
  intro i
  have h : (1/8 : ℝ)≤a i := ha.1 i
  linarith

lemma sourceBox_positive : sourceBox ⊆ (positive : Set Vector) := by
  intro u hu i
  have h : (1/2 : ℝ)≤u i := (hu i).1
  linarith

lemma transformed_zero {a : Param} (ha : a ∈ parameterBox) {f : Vector → ℂ}
    (hf : Function.support f ⊆ sourceBox) :
    transformed a f 0=(jacobian a 0 : ℂ)*f (criticalPoint a) := by
  rw [transformed_eq (parameter_lower ha) hf (zero_mem_target (parameter_positive ha)),inverse_zero (parameter_positive ha)]

/-- Exact global integral conversion: the compact amplitude removes the chart boundary. -/
lemma integral_eq {a : Param} (ha : a ∈ parameterBox) {f : Vector → ℂ}
    (hf : Function.support f ⊆ sourceBox) (s X : ℝ) :
    integral s X a f=cubicFactor s X a*
      ∫ z : Vector, transformed a f z*Complex.exp (I*((2*Real.pi*X*quadratic s z : ℝ) : ℂ)) := by
  have hpos : ∀ u ∉ (positive : Set Vector), f u=0 := by
    intro u hu
    by_contra hn
    exact hu (sourceBox_positive (hf hn))
  have htarget : ∀ z ∉ target a, transformed a f z=0 := by
    intro z hz
    by_contra hn
    exact hz (transformed_support_target (parameter_lower ha) hf hn)
  rw [integral,← setIntegral_eq_integral_of_forall_compl_eq_zero (fun u hu => by rw [hpos u hu,zero_mul])]
  rw [integral_normal_form ((parameter_positive ha) 0)]
  have he (z : Vector) (hz : z ∈ target a) :
      (jacobian a z : ℂ)*(f (inverse a z)*
        Complex.exp (I*((2*Real.pi*X*phase s (fun i => s*a i) (inverse a z) : ℝ) : ℂ)))=
      cubicFactor s X a*(transformed a f z*Complex.exp (I*((2*Real.pi*X*quadratic s z : ℝ) : ℂ))) := by
    rw [phase_inverse s ((parameter_positive ha) 0) hz,transformed_eq (parameter_lower ha) hf hz]
    have hp : I*((2*Real.pi*X*(-s*(a 0*a 1*a 2)+quadratic s z) : ℝ) : ℂ)=
        I*((-2*Real.pi*X*s*(a 0*a 1*a 2) : ℝ) : ℂ)+I*((2*Real.pi*X*quadratic s z : ℝ) : ℂ) := by push_cast;ring
    rw [hp,Complex.exp_add,cubicFactor]
    ring
  rw [setIntegral_congr_fun (isOpen_target a).measurableSet he,integral_const_mul]
  congr 1
  exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by rw [htarget z hz,zero_mul])

/-- The coefficient has the exact Hessian magnitude, cubic phase and signature factors. -/
lemma main_eq {a : Param} (ha : a ∈ parameterBox) {X : ℝ} (hX : 0<X) (s : ℝ) (f : Vector → ℂ) :
    main s X a f=((X^(-3/2 : ℝ)*Real.sqrt (2*(a 0*a 1*a 2)) : ℝ) : ℂ)*
      cubicFactor s X a*Complex.exp (-I*s*Real.pi/4)*f (criticalPoint a) := by
  have hc : (((2*X)^(-3/2 : ℝ) : ℝ) : ℂ)*(jacobian a 0 : ℂ)=
      ((X^(-3/2 : ℝ)*Real.sqrt (2*(a 0*a 1*a 2)) : ℝ) : ℂ) := by
    exact_mod_cast main_coefficient hX (parameter_positive ha)
  unfold main
  calc
    _ = ((((2*X)^(-3/2 : ℝ) : ℝ) : ℂ)*(jacobian a 0 : ℂ))*
      cubicFactor s X a*Complex.exp (-I*s*Real.pi/4)*f (criticalPoint a) := by ring
    _ = _ := by rw [hc]

def transformedSchwartz (a : Param) (ha : a ∈ parameterBox) (f : Vector → ℂ)
    (hf : ContDiff ℝ ∞ f) (hs : Function.support f ⊆ sourceBox) : SchwartzMap Vector ℂ :=
  (compact_transformed (parameter_lower ha) hs).toSchwartzMap (contDiff_transformed a hf)

lemma exists_transformed_masses : ∃ D : ℝ, 0<D ∧
    ∀ a (ha : a ∈ parameterBox), ∀ f : Vector → ℂ, ∀ hf : ContDiff ℝ ∞ f,
      ∀ hs : Function.support f ⊆ sourceBox, ∀ B : ℝ, 0≤B →
      (∀ j≤6, ∀ u, ‖iteratedFDeriv ℝ j f u‖≤B) →
      ∀ j≤6, TriplePhaseStationaryMoment.derivativeMass (transformedSchwartz a ha f hf hs) j≤D*B := by
  choose C hC hCb using exists_transformed_mass_bound
  let D : ℝ := ∑ j ∈ Finset.range 7, C j
  have hD : 0<D := Finset.sum_pos (fun j _ => hC j) (by simp)
  refine ⟨D,hD,?_⟩
  intro a ha f hf hs B hB hb j hj
  have h := hCb j a ha f hf hs B hB (fun i hi => hb i (hi.trans hj))
  have hcD : C j≤D := Finset.single_le_sum (fun i _ => (hC i).le) (Finset.mem_range.mpr (by omega))
  exact h.trans (mul_le_mul_of_nonneg_right hcD hB)

/-- Uniform first-order stationary phase for the literal positive-orthant phase, from six true amplitude jets. -/
theorem exists_stationary_bound : ∃ C : ℝ, 0<C ∧
    ∀ (s X : ℝ), s^2=1 → 0<X → ∀ a ∈ parameterBox, ∀ f : Vector → ℂ,
      ContDiff ℝ ∞ f → Function.support f ⊆ sourceBox →
      ∀ B : ℝ, 0≤B → (∀ j≤6, ∀ u, ‖iteratedFDeriv ℝ j f u‖≤B) →
      ‖integral s X a f-main s X a f‖≤C*B*X^(-5/2 : ℝ) := by
  obtain ⟨C,hC,hCb⟩ := exists_quadratic_bound
  obtain ⟨D,hD,hDb⟩ := exists_transformed_masses
  refine ⟨C*D,mul_pos hC hD,?_⟩
  intro s X hs hX a ha f hf hsupport B hB hb
  let H := transformedSchwartz a ha f hf hsupport
  have he := hCb s X hs hX H (D*B) (mul_nonneg hD.le hB) (hDb a ha f hf hsupport B hB hb)
  have hz : H 0=(jacobian a 0 : ℂ)*f (criticalPoint a) := transformed_zero ha hsupport
  rw [integral_eq ha hsupport s X,main]
  have hm : cubicFactor s X a*(((2*X)^(-3/2 : ℝ) : ℝ) : ℂ)*Complex.exp (-I*s*Real.pi/4)*
      (jacobian a 0 : ℂ)*f (criticalPoint a)=
      cubicFactor s X a*((((2*X)^(-3/2 : ℝ) : ℝ) : ℂ)*Complex.exp (-I*s*Real.pi/4)*H 0) := by rw [hz];ring
  rw [hm,← mul_sub,norm_mul]
  have hn : ‖cubicFactor s X a‖=1 := Complex.norm_exp_I_mul_ofReal _
  rw [hn,one_mul]
  exact he.trans_eq (by ring)

end DirichletWeylBound.TriplePhaseStationaryIntegral
