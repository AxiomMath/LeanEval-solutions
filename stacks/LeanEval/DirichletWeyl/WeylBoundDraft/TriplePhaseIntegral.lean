module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TriplePhaseNonstationary
public import LeanEval.DirichletWeyl.WeylBoundDraft.CoordinateIntegral

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.TriplePhaseIntegral
open ProductMellin TriplePhaseGeometry TriplePhaseNonstationary

/-- The fixed, true dyadic unit box. -/
def unitBox : Set Vector := box (fun _ => 1/2) (fun _ => 2)
def crossBox : Set (Fin 2 → ℝ) := Icc (fun _ => 1/2) (fun _ => 2)
def point (u : ℝ) (y : Fin 2 → ℝ) : Vector := CoordinateIntegral.insert 0 u y

def integral (s H c : ℝ) (m : Fin 3 → ℝ) (a : Vector → ℂ) : ℂ :=
  ∫ x : Vector, exp ((I*((2*Real.pi/c : ℝ) : ℂ))*(phase (s*H) m x : ℂ))*a x

lemma point_apply (u : ℝ) (y : Fin 2 → ℝ) :
    point u y 0=u ∧ point u y 1=y 0 ∧ point u y 2=y 1 := by
  exact ⟨rfl,rfl,rfl⟩

lemma contDiff_point (y : Fin 2 → ℝ) : ContDiff ℝ ∞ (fun u => point u y) := by
  have h := (CoordinateIntegral.coordinateLinearEquiv (0 : Fin 3)).toContinuousLinearEquiv.contDiff.comp
    (contDiff_id.prodMk (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ => y)))
  exact h

lemma point_mem (u : ℝ) (y : Fin 2 → ℝ) : point u y ∈ unitBox ↔ u ∈ Icc (1/2 : ℝ) 2 ∧ y ∈ crossBox := by
  simp only [unitBox,box,Set.mem_ofPred_eq,crossBox,Set.mem_Icc,Pi.le_def]
  constructor
  · intro h
    exact ⟨by simpa only [(point_apply u y).1] using h 0,
      ⟨fun i => by fin_cases i <;> first | exact (h 1).1 | exact (h 2).1,
       fun i => by fin_cases i <;> first | exact (h 1).2 | exact (h 2).2⟩⟩
  · rintro ⟨hu,hl,hh⟩ i
    fin_cases i
    · exact hu
    · exact ⟨hl 0,hh 0⟩
    · exact ⟨hl 1,hh 1⟩

lemma root_cross_bounds {y : Fin 2 → ℝ} (hy : y ∈ crossBox) :
    Real.sqrt (y 0*y 1) ∈ Icc (1/2 : ℝ) 2 := by
  have h0 := hy.1 0; have h1 := hy.1 1
  have hu0 := hy.2 0; have hu1 := hy.2 1
  have hp : 0≤y 0*y 1 := mul_nonneg (by linarith) (by linarith)
  have he := Real.sq_sqrt hp
  have hs := Real.sqrt_nonneg (y 0*y 1)
  constructor <;> nlinarith [mul_nonneg (by linarith : 0≤y 0-1/2) (by linarith : 0≤y 1-1/2),
    mul_nonneg (by linarith : 0≤2-y 0) (by linarith : 0≤2-y 1)]

lemma phase_point (s H : ℝ) (m : Fin 3 → ℝ) (y : Fin 2 → ℝ) {u : ℝ}
    (hu : u ∈ Icc (1/2 : ℝ) 2) :
    phase (s*H) m (point u y)=slicePhase s H (Real.sqrt (y 0*y 1)) (m 0) (m 1*y 0+m 2*y 1) u := by
  simp only [phase,height,Fin.sum_univ_succ,slicePhase]
  change 2*(s*H)*Real.sqrt (u*y 0*y 1)-(m 0*u+(m 1*y 0+(m 2*y 1+0))) =
    2*s*H*Real.sqrt (y 0*y 1)*TriplePhaseCoefficients.root u-m 0*u-(m 1*y 0+m 2*y 1)
  rw [TriplePhaseCoefficients.root_eq (by linarith [hu.1]),mul_assoc u,
    Real.sqrt_mul (by linarith [hu.1] : 0≤u)]
  ring

lemma continuous_phase (s : ℝ) (m : Fin 3 → ℝ) : Continuous (phase s m) := by
  unfold phase height
  fun_prop

lemma integrable_integrand (s H c : ℝ) (m : Fin 3 → ℝ) {a : Vector → ℂ}
    (ha : ContDiff ℝ ∞ a) (hs : Function.support a ⊆ unitBox) :
    Integrable (fun x => exp ((I*((2*Real.pi/c : ℝ) : ℂ))*(phase (s*H) m x : ℂ))*a x) := by
  have hc : HasCompactSupport a := HasCompactSupport.of_support_subset_isCompact (isCompact_box _ _) hs
  have hp := continuous_phase (s*H) m
  have ht : Continuous (fun x => exp ((I*((2*Real.pi/c : ℝ) : ℂ))*(phase (s*H) m x : ℂ))*a x) := by
    have := ha.continuous
    fun_prop
  exact ht.integrable_of_hasCompactSupport hc.mul_left

/-- Genuine three-dimensional decay by repeated partial-coordinate integration by parts.
The derivative hypothesis is on actual scalar slices of the compact smooth amplitude. -/
theorem exists_nonstationary_bound (n : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ s H c : ℝ, ∀ m : Fin 3 → ℝ, s^2=1 → 0<H → c≠0 → s*m 0≤0 →
    ∀ a : Vector → ℂ, ContDiff ℝ ∞ a → Function.support a ⊆ unitBox →
    ∀ B : ℝ, 0≤B →
      (∀ j≤n, ∀ y ∈ crossBox, ∀ u ∈ Icc (1/2 : ℝ) 2,
        ‖iteratedDeriv j (fun v => a (point v y)) u‖≤B) →
      ‖integral s H c m a‖ ≤ C*B*(|c|/(2*Real.pi*H))^n := by
  obtain ⟨D,hD,hDb⟩ := exists_slice_bound n
  let V := (volume crossBox).toReal
  refine ⟨D*V+1,by dsimp [V]; positivity,?_⟩
  intro s H c m hsign hH hc hm a ha hs B hB hb
  have hslice (y : Fin 2 → ℝ) : Function.support (fun u => a (point u y)) ⊆ Icc (1/2 : ℝ) 2 := by
    intro u hu
    exact ((point_mem u y).mp (hs hu)).1
  let F : (Fin 2 → ℝ) → ℂ := fun y => ∫ u : ℝ,
    exp ((I*((2*Real.pi/c : ℝ) : ℂ))*(phase (s*H) m (point u y) : ℂ))*a (point u y)
  have hzero (y : Fin 2 → ℝ) (hy : y ∉ crossBox) : F y=0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [] with u
    have hz : a (point u y)=0 := not_not.mp (fun hn => hy ((point_mem u y).mp (hs hn)).2)
    simp only [hz,mul_zero,Pi.zero_apply]
  have hbound (y : Fin 2 → ℝ) (hy : y ∈ crossBox) : ‖F y‖≤D*B*(|c|/(2*Real.pi*H))^n := by
    have he : F y=∫ u : ℝ, exp ((I*((2*Real.pi/c : ℝ) : ℂ))*
        (slicePhase s H (Real.sqrt (y 0*y 1)) (m 0) (m 1*y 0+m 2*y 1) u : ℂ))*a (point u y) := by
      apply integral_congr_ae
      filter_upwards [] with u
      by_cases hu : u ∈ Icc (1/2 : ℝ) 2
      · rw [phase_point s H m y hu]
      · have hz : a (point u y)=0 := not_not.mp (fun hn => hu (hslice y hn))
        simp only [hz,mul_zero]
    rw [he]
    exact hDb s H _ (m 0) _ c hsign hH hm (root_cross_bounds hy) hc _
      (ha.comp (contDiff_point y)) (hslice y) B hB (fun j hj u hu => hb j hj y hy u hu)
  have he : integral s H c m a=∫ y in crossBox, F y := by
    unfold integral
    rw [CoordinateIntegral.integral_eq_insert (integrable_integrand s H c m ha hs) 0]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm
  rw [he]
  have hle := norm_setIntegral_le_of_norm_le_const_ae' (isCompact_Icc.measure_lt_top (μ := volume))
    (Filter.Eventually.of_forall hbound)
  apply hle.trans
  dsimp [V]
  have hp : 0≤(|c|/(2*Real.pi*H))^n := pow_nonneg (div_nonneg (abs_nonneg c) (by positivity)) n
  change D*B*(|c|/(2*Real.pi*H))^n*(volume crossBox).toReal ≤ _
  nlinarith [mul_nonneg hB hp]

end DirichletWeylBound.TriplePhaseIntegral
