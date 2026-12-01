module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TriplePhaseStationaryGaussian

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex MeasureTheory Set Filter Real
open scoped Topology FourierTransform
namespace DirichletWeylBound.TriplePhaseStationaryAbel
open TriplePhaseStationaryGaussian
open CoshStationaryPhase (abelParameter abelParameter_re)

def parameters (η : ℝ) (r : Fin 3 → ℝ) : Fin 3 → ℂ := fun i => abelParameter η (r i)

lemma parameter_ne {r : ℝ} (hr : r≠0) : abelParameter 0 r≠0 := by simp [abelParameter,hr]

lemma boundary_ratio {r : ℝ} (hr : r≠0) : (Real.pi : ℂ)/abelParameter 0 r=(2*Real.pi/r : ℝ)*I := by
  apply (div_eq_iff (parameter_ne hr)).mpr
  unfold abelParameter
  push_cast
  field_simp
  ring_nf
  simp [I_sq,hr]

lemma tendsto_single_factor {r : ℝ} (hr : r≠0) :
    Tendsto (fun η : ℝ => CoshStationaryPhase.gaussianFactor (abelParameter η r))
      (𝓝[>] 0) (𝓝 (CoshStationaryPhase.gaussianFactor (abelParameter 0 r))) := by
  have hc : ContinuousAt (fun η : ℝ => (Real.pi : ℂ)/abelParameter η r) 0 :=
    continuousAt_const.div (by unfold abelParameter;fun_prop) (parameter_ne hr)
  have hs : (Real.pi : ℂ)/abelParameter 0 r ∈ Complex.slitPlane := by
    rw [boundary_ratio hr,Complex.mem_slitPlane_iff]
    right
    have hn : (2*Real.pi/r : ℝ)≠0 := div_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hr
    simpa using hn
  exact (hc.tendsto.cpow tendsto_const_nhds hs).mono_left nhdsWithin_le_nhds

lemma tendsto_factor {r : Fin 3 → ℝ} (hr : ∀ i, r i≠0) :
    Tendsto (fun η : ℝ => factor (parameters η r)) (𝓝[>] 0) (𝓝 (factor (parameters 0 r))) := by
  exact tendsto_finsetProd _ (fun i _ => tendsto_single_factor (hr i))

lemma tendsto_gaussian_integral (H : SchwartzMap Vector ℂ) (r : Fin 3 → ℝ) :
    Tendsto (fun η : ℝ => ∫ u : Vector, H u*gaussian (parameters η r) u)
      (𝓝[>] 0) (𝓝 (∫ u : Vector, H u*gaussian (parameters 0 r) u)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun u => ‖H u‖)
  · exact Eventually.of_forall (fun η => (H.continuous.mul (continuous_gaussian _)).aestronglyMeasurable)
  · filter_upwards [self_mem_nhdsWithin] with η hη
    exact Eventually.of_forall (fun u => by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (norm_gaussian_le_one
        (fun i => by rw [parameters,abelParameter_re];exact le_of_lt hη) u) (norm_nonneg _)).trans_eq (mul_one _))
  · exact H.integrable.norm
  · exact Eventually.of_forall (fun u => by
      have hc : Continuous (fun η : ℝ => H u*gaussian (parameters η r) u) := by
        unfold gaussian parameters CoshStationaryPhase.gaussian abelParameter
        fun_prop
      exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)

lemma tendsto_dual_integral (H : SchwartzMap Vector ℂ) {r : Fin 3 → ℝ} (hr : ∀ i, r i≠0) :
    Tendsto (fun η : ℝ => ∫ ξ : Vector, (𝓕 H) ξ*dual (parameters η r) ξ)
      (𝓝[>] 0) (𝓝 (∫ ξ : Vector, (𝓕 H) ξ*dual (parameters 0 r) ξ)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun ξ => ‖(𝓕 H) ξ‖)
  · exact Eventually.of_forall (fun η => ((𝓕 H).continuous.mul (continuous_dual _)).aestronglyMeasurable)
  · filter_upwards [self_mem_nhdsWithin] with η hη
    exact Eventually.of_forall (fun ξ => by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (norm_dual_le_one
        (fun i => by rw [parameters,abelParameter_re];exact le_of_lt hη) ξ) (norm_nonneg _)).trans_eq (mul_one _))
  · exact (𝓕 H).integrable.norm
  · exact Eventually.of_forall (fun ξ => by
      have hc (i : Fin 3) : ContinuousAt (fun η : ℝ => CoshStationaryPhase.dualGaussian (abelParameter η (r i)) (ξ i)) 0 := by
        unfold CoshStationaryPhase.dualGaussian
        apply Complex.continuous_exp.continuousAt.comp
        exact continuousAt_const.div (by unfold abelParameter;fun_prop) (parameter_ne (hr i))
      exact (tendsto_const_nhds.mul (tendsto_finsetProd _ (fun i _ => (hc i).tendsto))).mono_left nhdsWithin_le_nhds)

/-- An actual Abel-limit proof of the nondegenerate three-dimensional oscillatory Gaussian identity. -/
theorem stationary_boundary (H : SchwartzMap Vector ℂ) {r : Fin 3 → ℝ} (hr : ∀ i, r i≠0) :
    (∫ u : Vector, H u*gaussian (parameters 0 r) u)=
      factor (parameters 0 r)*∫ ξ : Vector, (𝓕 H) ξ*dual (parameters 0 r) ξ := by
  apply tendsto_nhds_unique (tendsto_gaussian_integral H r)
  apply ((tendsto_factor hr).mul (tendsto_dual_integral H hr)).congr'
  filter_upwards [self_mem_nhdsWithin] with η hη
  exact (gaussian_duality H (fun i => by rw [parameters,abelParameter_re];exact hη)).symm

end DirichletWeylBound.TriplePhaseStationaryAbel
