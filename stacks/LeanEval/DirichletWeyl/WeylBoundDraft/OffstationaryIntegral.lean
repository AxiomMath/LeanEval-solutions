module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OffstationarySlice
public import LeanEval.DirichletWeyl.WeylBoundDraft.OffstationaryCoordinates

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.OffstationaryIntegral
open TriplePhaseGeometry TriplePhaseNonstationary TriplePhaseIntegral CoordinateIntegral OffstationaryCoordinates

/-- Genuine three-dimensional decay by repeated partial-coordinate integration by parts.
The derivative hypothesis is on actual scalar slices of the compact smooth amplitude. -/
theorem exists_coordinate_bound (n : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ s H c : ℝ, ∀ m : Fin 3 → ℝ, ∀ k : Fin 3, s^2=1 → 0<H → c≠0 → OffstationarySlice.Offstationary s H (m k) →
    ∀ a : Vector → ℂ, ContDiff ℝ ∞ a → Function.support a ⊆ unitBox →
    ∀ B : ℝ, 0≤B →
      (∀ j≤n, ∀ x, ‖iteratedFDeriv ℝ j a x‖≤B) →
      ‖integral s H c m a‖ ≤ C*B*(|c|/(2*Real.pi*OffstationarySlice.scale H (m k)))^n := by
  obtain ⟨D,hD,hDb⟩ := OffstationarySlice.exists_bound n
  let V := (volume crossBox).toReal
  refine ⟨D*V+1,by dsimp [V]; positivity,?_⟩
  intro s H c m k hsign hH hc hm a ha hs B hB hb
  have hslice (y : Fin 2 → ℝ) : Function.support (fun u => a (insert k u y)) ⊆ Icc (1/2 : ℝ) 2 := by
    intro u hu
    exact ((insert_mem k u y).mp (hs hu)).1
  let F : (Fin 2 → ℝ) → ℂ := fun y => ∫ u : ℝ,
    exp ((I*((2*Real.pi/c : ℝ) : ℂ))*(phase (s*H) m (insert k u y) : ℂ))*a (insert k u y)
  have hzero (y : Fin 2 → ℝ) (hy : y ∉ crossBox) : F y=0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [] with u
    have hz : a (insert k u y)=0 := not_not.mp (fun hn => hy ((insert_mem k u y).mp (hs hn)).2)
    simp only [hz,mul_zero,Pi.zero_apply]
  have hbound (y : Fin 2 → ℝ) (hy : y ∈ crossBox) : ‖F y‖≤D*B*(|c|/(2*Real.pi*OffstationarySlice.scale H (m k)))^n := by
    have he : F y=∫ u : ℝ, exp ((I*((2*Real.pi/c : ℝ) : ℂ))*
        (slicePhase s H (Real.sqrt (y 0*y 1)) (m k) (m (k.succAbove 0)*y 0+m (k.succAbove 1)*y 1) u : ℂ))*a (insert k u y) := by
      apply integral_congr_ae
      filter_upwards [] with u
      by_cases hu : u ∈ Icc (1/2 : ℝ) 2
      · rw [phase_insert k s H m y hu]
      · have hz : a (insert k u y)=0 := not_not.mp (fun hn => hu (hslice y hn))
        simp only [hz,mul_zero]
    rw [he]
    exact hDb s H _ (m k) _ c hsign hH hm (root_cross_bounds hy) hc _
      (ha.comp (contDiff_insert k y)) (hslice y) B hB (fun j hj u hu => (norm_slice_deriv_le a ha k y u j).trans (hb j hj _))
  have he : integral s H c m a=∫ y in crossBox, F y := by
    unfold TriplePhaseIntegral.integral
    rw [CoordinateIntegral.integral_eq_insert (integrable_integrand s H c m ha hs) k]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm
  rw [he]
  have hle := norm_setIntegral_le_of_norm_le_const_ae' (isCompact_Icc.measure_lt_top (μ := volume))
    (Filter.Eventually.of_forall hbound)
  apply hle.trans
  dsimp [V]
  have hL := OffstationarySlice.scale_pos (M := m k) hH
  have hp : 0≤(|c|/(2*Real.pi*OffstationarySlice.scale H (m k)))^n := pow_nonneg (div_nonneg (abs_nonneg c) (by positivity)) n
  change D*B*(|c|/(2*Real.pi*OffstationarySlice.scale H (m k)))^n*(volume crossBox).toReal ≤ _
  nlinarith [mul_nonneg hB hp]

def frequencyScale (H : ℝ) (m : Fin 3 → ℝ) : ℝ := H+∑ i, |m i|

def Offstationary (s H : ℝ) (m : Fin 3 → ℝ) : Prop :=
  ∃ k, OffstationarySlice.Offstationary s H (m k)

lemma frequencyScale_pos {H : ℝ} (hH : 0<H) (m : Fin 3 → ℝ) : 0<frequencyScale H m := by
  unfold frequencyScale
  exact add_pos_of_pos_of_nonneg hH (Finset.sum_nonneg (fun _ _ => abs_nonneg _))

/-- An offending coordinate can be chosen to control the complete frequency size. -/
lemma exists_controlling_coordinate {s H : ℝ} {m : Fin 3 → ℝ} (hH : 0<H)
    (hoff : Offstationary s H m) : ∃ k, OffstationarySlice.Offstationary s H (m k) ∧
      frequencyScale H m ≤ 25*OffstationarySlice.scale H (m k) := by
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ (fun i : Fin 3 => |m i|) Finset.univ_nonempty
  have hmax (i : Fin 3) := hk i (Finset.mem_univ i)
  by_cases hlarge : 4*H≤|m k|
  · refine ⟨k,Or.inr (Or.inr hlarge),?_⟩
    simp only [frequencyScale,Fin.sum_univ_three,OffstationarySlice.scale]
    linarith [hmax 0,hmax 1,hmax 2,abs_nonneg (m k)]
  · obtain ⟨j,hj⟩ := hoff
    refine ⟨j,hj,?_⟩
    simp only [frequencyScale,Fin.sum_univ_three,OffstationarySlice.scale]
    have hh : |m k|<4*H := lt_of_not_ge hlarge
    linarith [hmax 0,hmax 1,hmax 2,abs_nonneg (m j)]

/-- Full polynomial decay, with constants uniform in all signed frequencies. -/
theorem exists_bound (n : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ s H c : ℝ, ∀ m : Fin 3 → ℝ, s^2=1 → 0<H → c≠0 → Offstationary s H m →
    ∀ a : Vector → ℂ, ContDiff ℝ ∞ a → Function.support a ⊆ unitBox →
    ∀ B : ℝ, 0≤B → (∀ j≤n, ∀ x, ‖iteratedFDeriv ℝ j a x‖≤B) →
      ‖integral s H c m a‖ ≤ C*B*(|c|/frequencyScale H m)^n := by
  obtain ⟨C,hC,hCb⟩ := exists_coordinate_bound n
  refine ⟨C*(25/(2*Real.pi))^n,by positivity,?_⟩
  intro s H c m hs hH hc hoff a ha hsa B hB hb
  obtain ⟨k,hk,hsize⟩ := exists_controlling_coordinate hH hoff
  have hL := OffstationarySlice.scale_pos (M := m k) hH
  have hF := frequencyScale_pos hH m
  have hr : |c|/(2*Real.pi*OffstationarySlice.scale H (m k)) ≤
      (25/(2*Real.pi))*(|c|/frequencyScale H m) := by
    calc
      _ = (|c|/(2*Real.pi))*(1/OffstationarySlice.scale H (m k)) := by ring
      _ ≤ (|c|/(2*Real.pi))*(25/frequencyScale H m) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (div_le_div_iff₀ hL hF).mpr (by simpa using hsize)
      _ = _ := by ring
  apply (hCb s H c m k hs hH hc hk a ha hsa B hB hb).trans
  have hp := pow_le_pow_left₀ (by positivity : 0≤|c|/(2*Real.pi*OffstationarySlice.scale H (m k))) hr n
  calc
    _ ≤ C*B*((25/(2*Real.pi))*(|c|/frequencyScale H m))^n :=
      mul_le_mul_of_nonneg_left hp (mul_nonneg hC.le hB)
    _ = _ := by rw [mul_pow]; ring

end DirichletWeylBound.OffstationaryIntegral
