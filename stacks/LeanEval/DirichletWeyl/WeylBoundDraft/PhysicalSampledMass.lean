module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PhysicalSampledBand

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PhysicalSampledMass
open Complex Real Set HOctantPoisson
open NonoscillatoryDyadicAssembly (Index primal dual modulus)

/-- The sum of the two separate physical block norms is exactly the original sampled mass. -/
lemma block_norm_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (T d : ℝ) (v : Index) (e : Signs) :
    ‖∑w∈StationaryRemainderRange.band q (dual v) (modulus v),ActualPlusPhysicalSum.originalTerm χ T d v e w‖+
    ‖∑w∈StationaryRemainderRange.band q (dual v) (modulus v),ActualMinusPhysicalSum.term χ T d v e w‖=
      ActualSmallPhaseBound.mass χ T d (primal v) e (dual v) (modulus v) DyadicFourierCutoff.modulusWindow := by
  have hC : 0<modulus v := pow_pos (by norm_num) _
  have hparity : ‖χ (-1)‖=1 := by simpa using χ.unit_norm_eq_one (-1 : (ZMod q)ˣ)
  rw [PhysicalSampledBand.plus_band_eq χ hχ,PhysicalSampledBand.minus_band_eq χ hχ]
  simp only [norm_mul,norm_div,norm_pow,norm_one,hparity,Complex.norm_natCast,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hC]
  unfold ActualSmallPhaseBound.mass PhysicalSampledBand.window
  ring

/-- Separate full plus/minus norms are controlled together, without cancellation between signs. -/
theorem norm_sum_le_mass {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (T d : ℝ) (S : Finset Index) :
    ‖ActualPlusPhysicalSum.original χ T d S‖+‖ActualMinusPhysicalSum.original χ T d S‖≤
      ∑v∈S,∑e : Signs,ActualSmallPhaseBound.mass χ T d (primal v) e (dual v) (modulus v) DyadicFourierCutoff.modulusWindow := by
  have hp : ‖ActualPlusPhysicalSum.original χ T d S‖≤
      ∑v∈S,∑e : Signs,‖∑w∈StationaryRemainderRange.band q (dual v) (modulus v),ActualPlusPhysicalSum.originalTerm χ T d v e w‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum (fun _ _ => norm_sum_le _ _))
  have hm : ‖ActualMinusPhysicalSum.original χ T d S‖≤
      ∑v∈S,∑e : Signs,‖∑w∈StationaryRemainderRange.band q (dual v) (modulus v),ActualMinusPhysicalSum.term χ T d v e w‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum (fun _ _ => norm_sum_le _ _))
  calc
    _ ≤ (∑v∈S,∑e : Signs,‖∑w∈StationaryRemainderRange.band q (dual v) (modulus v),ActualPlusPhysicalSum.originalTerm χ T d v e w‖)+
        ∑v∈S,∑e : Signs,‖∑w∈StationaryRemainderRange.band q (dual v) (modulus v),ActualMinusPhysicalSum.term χ T d v e w‖ := add_le_add hp hm
    _ = _ := by
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun e _ => block_norm_eq χ hχ T d v e))

lemma norm_plus_le_mass {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (T d : ℝ) (S : Finset Index) :
    ‖ActualPlusPhysicalSum.original χ T d S‖≤
      ∑v∈S,∑e : Signs,ActualSmallPhaseBound.mass χ T d (primal v) e (dual v) (modulus v) DyadicFourierCutoff.modulusWindow :=
  (le_add_of_nonneg_right (norm_nonneg _)).trans (norm_sum_le_mass χ hχ T d S)

lemma norm_minus_le_mass {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (T d : ℝ) (S : Finset Index) :
    ‖ActualMinusPhysicalSum.original χ T d S‖≤
      ∑v∈S,∑e : Signs,ActualSmallPhaseBound.mass χ T d (primal v) e (dual v) (modulus v) DyadicFourierCutoff.modulusWindow :=
  (le_add_of_nonneg_left (norm_nonneg _)).trans (norm_sum_le_mass χ hχ T d S)

end DirichletWeylBound.PhysicalSampledMass
