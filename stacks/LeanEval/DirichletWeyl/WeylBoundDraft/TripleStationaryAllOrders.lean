module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TripleStationarySeries
public import LeanEval.DirichletWeyl.WeylBoundDraft.TriplePhaseStationaryIntegral

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real MeasureTheory Set
open scoped ContDiff FourierTransform
namespace DirichletWeylBound.TripleStationaryAllOrders
open TriplePhaseStationaryGaussian TriplePhaseStationaryMap TriplePhaseStationaryAmplitude
open TriplePhaseStationaryMoment TriplePhaseStationaryIntegral

lemma coefficient_factor (N : ℕ) {X : ℝ} (hX : 0<X) :
    (2*X)^(-3/2 : ℝ)*(Real.pi/(2*X))^N=
      (2 : ℝ)^(-3/2 : ℝ)*(Real.pi/2)^N*X^(-3/2-(N : ℝ)) := by
  have he : X^(-(N : ℝ))=(X^N)⁻¹ := by rw [Real.rpow_neg hX.le,Real.rpow_natCast]
  rw [Real.mul_rpow (by norm_num) hX.le,show Real.pi/(2*X)=(Real.pi/2)/X by ring,div_pow,show (Real.pi/2)^N/X^N=(Real.pi/2)^N*X^(-(N : ℝ)) by rw [he];rfl]
  calc
    _ = (2 : ℝ)^(-3/2 : ℝ)*(Real.pi/2)^N*(X^(-3/2 : ℝ)*X^(-(N : ℝ))) := by ring
    _ = _ := by rw [← Real.rpow_add hX,sub_eq_add_neg]

/-- Arbitrary-order quadratic stationary phase with actual finite derivative masses. -/
theorem exists_quadratic_bound (N : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ (s X : ℝ), s^2=1 → 0<X → ∀ (H : SchwartzMap TriplePhaseStationaryGaussian.Vector ℂ) (B : ℝ), 0≤B →
      (∀ j≤2*N+4, derivativeMass H j≤B) →
      ‖(∫ u : TriplePhaseStationaryGaussian.Vector, H u*Complex.exp (I*((2*Real.pi*X*quadratic s u : ℝ) : ℂ)))-
        (((2*X)^(-3/2 : ℝ) : ℝ) : ℂ)*Complex.exp (-I*s*Real.pi/4)*TripleStationaryOperator.expansion N s X H 0‖≤
        C*B*X^(-3/2-(N : ℝ)) := by
  obtain ⟨D,hD,hDb⟩ := TripleStationaryMoments.exists_moment_bound (2*N)
  let A : ℝ := (2 : ℝ)^(-3/2 : ℝ)*(Real.pi/2)^N
  refine ⟨A*D,by dsimp [A];positivity,?_⟩
  intro s X hs hX H B hB hb
  have he := TripleStationarySeries.stationary_remainder N hs hX H
  rw [coefficient_factor N hX] at he
  apply he.trans
  calc
    _ ≤ (A*X^(-3/2-(N : ℝ)))*(D*B) := mul_le_mul_of_nonneg_left (hDb H B hB hb) (by dsimp [A];positivity)
    _ = _ := by ring

lemma exists_transformed_masses (n : ℕ) : ∃ D : ℝ, 0<D ∧
    ∀ (a : Param) (ha : a∈parameterBox) (f : TriplePhaseGeometry.Vector → ℂ) (hf : ContDiff ℝ ∞ f)
      (hs : Function.support f ⊆ sourceBox) (B : ℝ), 0≤B →
      (∀ j≤n, ∀ u : TriplePhaseGeometry.Vector, ‖iteratedFDeriv ℝ j f u‖≤B) →
      ∀ j≤n, derivativeMass (transformedSchwartz a ha f hf hs) j≤D*B := by
  choose D hD hb using TriplePhaseStationaryJets.exists_transformed_mass_bound
  let C : ℝ := 1+∑ j ∈ Finset.range (n+1), D j
  have hC : 0<C := by
    have ht := Finset.sum_nonneg (s := Finset.range (n+1)) (f := D) (fun j _ => (hD j).le)
    dsimp [C];linarith
  refine ⟨C,hC,?_⟩
  intro a ha f hf hs B hB hjet j hj
  have h := hb j a ha f hf hs B hB (fun k hk u => hjet k (hk.trans hj) u)
  have hDC : D j≤C := by
    have ht := Finset.single_le_sum (f := D) (fun k _ => (hD k).le)
      (show j∈Finset.range (n+1) from Finset.mem_range.mpr (by omega))
    dsimp [C];linarith
  exact h.trans (mul_le_mul_of_nonneg_right hDC hB)

/-- The complete finite expansion; its coefficients are differential operators of the true Jacobian amplitude at the chart origin. -/
def main (N : ℕ) (s X : ℝ) (a : Param) (ha : a∈parameterBox)
    (f : TriplePhaseGeometry.Vector → ℂ) (hf : ContDiff ℝ ∞ f) (hs : Function.support f ⊆ sourceBox) : ℂ :=
  cubicFactor s X a*((((2*X)^(-3/2 : ℝ) : ℝ) : ℂ)*Complex.exp (-I*s*Real.pi/4)*
    TripleStationaryOperator.expansion N s X (transformedSchwartz a ha f hf hs) 0)

/-- The literal nonquadratic three-dimensional phase has an arbitrary-order uniform expansion. -/
theorem exists_bound (N : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ (s X : ℝ), s^2=1 → 0<X → ∀ (a : Param) (ha : a∈parameterBox)
      (f : TriplePhaseGeometry.Vector → ℂ) (hf : ContDiff ℝ ∞ f) (hsupport : Function.support f ⊆ sourceBox)
      (B : ℝ), 0≤B → (∀ j≤2*N+4, ∀ u : TriplePhaseGeometry.Vector, ‖iteratedFDeriv ℝ j f u‖≤B) →
      ‖TriplePhaseStationaryIntegral.integral s X a f-main N s X a ha f hf hsupport‖≤C*B*X^(-3/2-(N : ℝ)) := by
  obtain ⟨C,hC,hCb⟩ := exists_quadratic_bound N
  obtain ⟨D,hD,hDb⟩ := exists_transformed_masses (2*N+4)
  refine ⟨C*D,mul_pos hC hD,?_⟩
  intro s X hs hX a ha f hf hsupport B hB hb
  have h := hCb s X hs hX (transformedSchwartz a ha f hf hsupport) (D*B) (mul_nonneg hD.le hB)
    (hDb a ha f hf hsupport B hB hb)
  rw [TriplePhaseStationaryIntegral.integral_eq ha hsupport,main,← mul_sub,norm_mul]
  have he : ‖cubicFactor s X a‖=1 := Complex.norm_exp_I_mul_ofReal _
  rw [he,one_mul]
  exact h.trans_eq (by ring)

lemma main_one (s X : ℝ) (a : Param) (ha : a∈parameterBox)
    (f : TriplePhaseGeometry.Vector → ℂ) (hf : ContDiff ℝ ∞ f) (hsupport : Function.support f ⊆ sourceBox) :
    main 1 s X a ha f hf hsupport=TriplePhaseStationaryIntegral.main s X a f := by
  unfold main TripleStationaryOperator.expansion TripleStationaryOperator.coefficient TripleStationaryOperator.iterate
  simp only [Finset.range_one,Finset.sum_singleton,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,
    Function.iterate_zero,one_smul,id_eq]
  change cubicFactor s X a*((((2*X)^(-3/2 : ℝ) : ℝ) : ℂ)*Complex.exp (-I*s*Real.pi/4)*transformed a f 0)=_
  rw [transformed_zero ha hsupport]
  unfold TriplePhaseStationaryIntegral.main
  ring

end DirichletWeylBound.TripleStationaryAllOrders
