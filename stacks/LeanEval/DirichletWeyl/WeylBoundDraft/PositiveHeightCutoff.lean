module
import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.PositiveHeightCutoff
open Complex Filter Set
open scoped Topology

@[expose] def ramp (x : ℝ) : ℝ := max 0 (min 1 x)
@[expose] def radius (n : ℕ) : ℝ := n+2
@[expose] def cutoff (n : ℕ) (y : ℝ) : ℝ := ramp (radius n*y-1)*ramp (radius n-y)

lemma radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity
lemma ramp_nonneg (x : ℝ) : 0 ≤ ramp x := le_max_left _ _
lemma ramp_le_one (x : ℝ) : ramp x ≤ 1 := max_le (by norm_num) (min_le_left _ _)
lemma ramp_eq_zero {x : ℝ} (hx : x ≤ 0) : ramp x = 0 := by simp [ramp, min_eq_right (by linarith : x ≤ 1),max_eq_left hx]
lemma ramp_eq_one {x : ℝ} (hx : 1 ≤ x) : ramp x = 1 := by simp [ramp,min_eq_left hx]
lemma continuous_cutoff (n : ℕ) : Continuous (cutoff n) := by unfold cutoff ramp; fun_prop
lemma cutoff_nonneg (n : ℕ) (y : ℝ) : 0 ≤ cutoff n y := mul_nonneg (ramp_nonneg _) (ramp_nonneg _)
lemma cutoff_le_one (n : ℕ) (y : ℝ) : cutoff n y ≤ 1 := by
  exact (mul_le_mul (ramp_le_one _) (ramp_le_one _) (ramp_nonneg _) (by norm_num)).trans_eq (one_mul _)

lemma support_cutoff (n : ℕ) : Function.support (cutoff n) ⊆ Icc (1/radius n) (radius n) := by
  intro y hy
  constructor
  · by_contra h
    have hy' : radius n*y-1 ≤ 0 := by
      have := (lt_div_iff₀ (radius_pos n)).mp (lt_of_not_ge h)
      nlinarith
    exact hy (by simp [cutoff,ramp_eq_zero hy'])
  · by_contra h
    have hy' : radius n-y ≤ 0 := by linarith
    exact hy (by simp [cutoff,ramp_eq_zero hy'])

lemma eventually_cutoff_one {y : ℝ} (hy : 0 < y) : ∀ᶠ n : ℕ in atTop, cutoff n y=1 := by
  obtain ⟨N,hN⟩ := exists_nat_gt (max (2/y) (y+1))
  filter_upwards [eventually_ge_atTop N] with n hn
  have hR : max (2/y) (y+1) < radius n := by
    have : (N:ℝ) ≤ n := by exact_mod_cast hn
    dsimp [radius]
    linarith
  have h1 : 1 ≤ radius n*y-1 := by
    have := (div_lt_iff₀ hy).mp ((le_max_left _ _).trans_lt hR)
    linarith
  have h2 : 1 ≤ radius n-y := by linarith [le_max_right (2/y) (y+1)]
  simp [cutoff,ramp_eq_one h1,ramp_eq_one h2]

/-- A globally continuous compact-height approximation to the genuine complex height power. -/
@[expose] def power (n : ℕ) (s : ℂ) (y : ℝ) : ℂ :=
  (cutoff n y:ℂ)*((max y (1/radius n):ℝ):ℂ)^s

lemma continuous_power (n : ℕ) (s : ℂ) : Continuous (power n s) := by
  unfold power
  apply (Complex.continuous_ofReal.comp (continuous_cutoff n)).mul
  apply Continuous.cpow (by fun_prop) continuous_const
  intro y
  exact Complex.ofReal_mem_slitPlane.mpr ((one_div_pos.mpr (radius_pos n)).trans_le (le_max_right _ _))

lemma power_eq (n : ℕ) (s : ℂ) {y : ℝ} (_hy : 0 < y) :
    power n s y = (cutoff n y:ℂ)*(y:ℂ)^s := by
  by_cases h : cutoff n y=0
  · simp [power,h]
  · rw [power,max_eq_left (support_cutoff n h).1]

lemma support_power (n : ℕ) (s : ℂ) : Function.support (power n s) ⊆ Icc (1/radius n) (radius n) := by
  intro y hy
  apply support_cutoff n
  intro hz
  exact hy (by simp [power,hz])

lemma norm_power_le (n : ℕ) (s : ℂ) {y : ℝ} (hy : 0<y) : ‖power n s y‖ ≤ ‖(y:ℂ)^s‖ := by
  rw [power_eq n s hy,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (cutoff_nonneg n y)]
  exact mul_le_of_le_one_left (norm_nonneg _) (cutoff_le_one n y)

lemma tendsto_power (s : ℂ) {y : ℝ} (hy : 0<y) :
    Tendsto (fun n => power n s y) atTop (𝓝 ((y:ℂ)^s)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_cutoff_one hy] with n hn
  simp [power_eq n s hy,hn]

end DirichletWeylBound.PositiveHeightCutoff
