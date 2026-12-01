module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualPhysicalSampling

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PhysicalSampledBand
open Complex Real Set HOctantPoisson
open NonoscillatoryDyadicAssembly (Index primal dual modulus)

/-- The literal sampled cutoff with the original inverse-square modulus window. -/
def window (q : ℕ) (v : Index) : HSeriesMellin.Space → ℝ :=
  ActualScaledPhaseBound.cutoff (RescaledFourierProfile.physicalScales q (dual v) (modulus v))
    DyadicFourierCutoff.modulusWindow

lemma window_zero {q : ℕ} [NeZero q] (v : Index) (w : GlobalHSeries.Index)
    (hw : w∉StationaryRemainderRange.band q (dual v) (modulus v)) : window q v (HSeriesMellin.point w)=0 := by
  have hz : StationaryRemainderRange.cutoff q (dual v) (modulus v) w=0 := by
    by_contra h
    exact hw (StationaryRemainderRange.cutoff_mem_band (fun _ => pow_pos (by norm_num) _) (pow_pos (by norm_num) _) w h)
  have he := ActualPhysicalSampling.window_ratio (q := q) v w
  rw [hz,Complex.ofReal_zero,zero_div] at he
  have hq : (q : ℂ)≠0 := by exact_mod_cast NeZero.ne q
  have hC0 : 0<modulus v := pow_pos (by norm_num) _
  have hC : (modulus v : ℂ)≠0 := by exact_mod_cast hC0.ne'
  have hh := (div_eq_zero_iff.mp he).resolve_right (mul_ne_zero hq (pow_ne_zero _ hC))
  exact_mod_cast hh

lemma plus_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d : ℝ) (v : Index) (e : Signs)
    (w : GlobalHSeries.Index) (hw : w∉StationaryRemainderRange.band q (dual v) (modulus v)) :
    HActualMellin.sampledPlus χ T d (primal v) e (window q v) w=0 := by
  simp only [HActualMellin.sampledPlus,window_zero v w hw,Complex.ofReal_zero,zero_mul]

lemma minus_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d : ℝ) (v : Index) (e : Signs)
    (w : GlobalHSeries.Index) (hw : w∉StationaryRemainderRange.band q (dual v) (modulus v)) :
    HActualMellin.sampledMinus χ T d (primal v) e (window q v) w=0 := by
  simp only [HActualMellin.sampledMinus,window_zero v w hw,Complex.ofReal_zero,zero_mul]

lemma summable_norm_plus {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d : ℝ) (v : Index) (e : Signs) :
    Summable (fun w => ‖HActualMellin.sampledPlus χ T d (primal v) e (window q v) w‖) := by
  apply summable_of_ne_finset_zero (s := StationaryRemainderRange.band q (dual v) (modulus v))
  intro w hw
  rw [plus_zero χ T d v e w hw,norm_zero]

lemma summable_norm_minus {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d : ℝ) (v : Index) (e : Signs) :
    Summable (fun w => ‖HActualMellin.sampledMinus χ T d (primal v) e (window q v) w‖) := by
  apply summable_of_ne_finset_zero (s := StationaryRemainderRange.band q (dual v) (modulus v))
  intro w hw
  rw [minus_zero χ T d v e w hw,norm_zero]

lemma tsum_plus {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d : ℝ) (v : Index) (e : Signs) :
    (∑'w,HActualMellin.sampledPlus χ T d (primal v) e (window q v) w)=
      ∑w∈StationaryRemainderRange.band q (dual v) (modulus v),HActualMellin.sampledPlus χ T d (primal v) e (window q v) w :=
  _root_.tsum_eq_sum (plus_zero χ T d v e)

lemma tsum_minus {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d : ℝ) (v : Index) (e : Signs) :
    (∑'w,HActualMellin.sampledMinus χ T d (primal v) e (window q v) w)=
      ∑w∈StationaryRemainderRange.band q (dual v) (modulus v),HActualMellin.sampledMinus χ T d (primal v) e (window q v) w :=
  _root_.tsum_eq_sum (minus_zero χ T d v e)

/-- Exact physical plus band sum, retaining the single genuine character parity factor. -/
lemma plus_band_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (T d : ℝ) (v : Index) (e : Signs) :
    (∑w∈StationaryRemainderRange.band q (dual v) (modulus v),ActualPlusPhysicalSum.originalTerm χ T d v e w)=
      χ (-1)/((q : ℂ)*(modulus v : ℂ)^2)*∑'w,HActualMellin.sampledPlus χ T d (primal v) e (window q v) w := by
  rw [tsum_plus,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [ActualPhysicalSampling.plus_term_eq χ hχ]
  unfold window
  ring

/-- Exact physical minus band sum; both parity factors have canceled in the genuine arithmetic. -/
lemma minus_band_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (T d : ℝ) (v : Index) (e : Signs) :
    (∑w∈StationaryRemainderRange.band q (dual v) (modulus v),ActualMinusPhysicalSum.term χ T d v e w)=
      (1/((q : ℂ)*(modulus v : ℂ)^2))*∑'w,HActualMellin.sampledMinus χ T d (primal v) e (window q v) w := by
  rw [tsum_minus,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [ActualPhysicalSampling.minus_term_eq χ hχ]
  unfold window
  ring

end DirichletWeylBound.PhysicalSampledBand
