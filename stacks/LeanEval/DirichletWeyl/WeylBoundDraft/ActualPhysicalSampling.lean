module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualPlusPhysicalSum
public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualMinusPhysicalSum
public import LeanEval.DirichletWeyl.WeylBoundDraft.FullNonoscillatoryDyadicAssembly

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ActualPhysicalSampling
open Complex Real Set HOctantPoisson
open NonoscillatoryDyadicAssembly (Index primal dual modulus)
open scoped FourierTransform

/-- The physical frequency is exactly the original Poisson lattice frequency. -/
theorem frequency_eq (q : ℕ) (e : Signs) (w : GlobalHSeries.Index) :
    TriplePhaseFourier.frequency (StationaryRemainderRange.modulus q w)
      (StationaryRemainderRange.frequencies e w)=
      MultidimensionalPoisson.latticePoint 3 (((q*w.2.2.val:ℕ):ℝ)⁻¹)
        (octant e (HActualMellin.frequency w)) := by
  ext i
  simp [TriplePhaseFourier.frequency,StationaryRemainderRange.frequencies,
    StationaryRemainderRange.modulus_eq,MultidimensionalPoisson.latticePoint,
    div_eq_mul_inv,mul_comm]

/-- The inverse-square modulus window matches the actual c-squared denominator. -/
theorem window_ratio {q : ℕ} [NeZero q] (v : Index) (w : GlobalHSeries.Index) :
    (ActualScaledPhaseBound.cutoff (RescaledFourierProfile.physicalScales q (dual v) (modulus v))
      DyadicFourierCutoff.modulusWindow (HSeriesMellin.point w):ℂ)/((q:ℂ)*(modulus v:ℂ)^2)=
      (StationaryRemainderRange.cutoff q (dual v) (modulus v) w:ℂ)/
        ((q:ℂ)*(StationaryRemainderRange.modulus q w:ℂ)^2) := by
  have hw := DyadicFourierCutoff.physical_modulusWindow (q := q) (C := modulus v) (dual v)
    (pow_ne_zero _ (by norm_num : (2:ℝ)≠0)) (HSeriesMellin.point w)
  change _/(modulus v)^2=StationaryRemainderRange.cutoff q (dual v) (modulus v) w /
    (StationaryRemainderRange.modulus q w)^2 at hw
  have hc : (ActualScaledPhaseBound.cutoff (RescaledFourierProfile.physicalScales q (dual v) (modulus v))
      DyadicFourierCutoff.modulusWindow (HSeriesMellin.point w):ℂ)/(modulus v:ℂ)^2=
      (StationaryRemainderRange.cutoff q (dual v) (modulus v) w:ℂ)/(StationaryRemainderRange.modulus q w:ℂ)^2 := by
    exact_mod_cast hw
  convert congrArg (fun z : ℂ => z/(q:ℂ)) hc using 1 <;> ring

/-- Exact positive arithmetic, phase and Fourier normalization. -/
theorem plus_term_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (T d : ℝ) (v : Index) (e : Signs) (w : GlobalHSeries.Index) :
    ActualPlusPhysicalSum.originalTerm χ T d v e w=
      χ (-1)*HActualMellin.sampledPlus χ T d (primal v) e
        (ActualScaledPhaseBound.cutoff (RescaledFourierProfile.physicalScales q (dual v) (modulus v))
          DyadicFourierCutoff.modulusWindow) w / ((q:ℂ)*(modulus v:ℂ)^2) := by
  let : NeZero w.2.2.val := ⟨w.2.2.ne_zero⟩
  rw [ActualPlusPhysicalSum.originalTerm,StationaryRemainderArithmetic.factor_octant χ hχ,
    frequency_eq,StationaryRemainderRange.modulus_eq]
  unfold HActualMellin.sampledPlus HOctantPoisson.plusTerm
  have hw := window_ratio (q := q) v w
  rw [StationaryRemainderRange.modulus_eq] at hw
  push_cast at hw
  calc
    _ = χ (-1)*((StationaryRemainderRange.cutoff q (dual v) (modulus v) w:ℂ)/
        ((q:ℂ)*((q*w.2.2.val:ℕ):ℂ)^2))*
        ((if (HActualMellin.frequency w 0).val.Coprime w.2.2.val then
          CompleteCharacterSumH.H χ (HActualMellin.frequency w 0).val (HActualMellin.frequency w 1).val
            ((HActualMellin.frequency w 2).val*(signProduct q e:ZMod q)) w.2.2.val else 0)*
          ZMod.stdAddChar (((octant e (HActualMellin.frequency w)) 0*
            (octant e (HActualMellin.frequency w)) 1*(octant e (HActualMellin.frequency w)) 2:ℤ):ZMod (q*w.2.2.val))*
          𝓕 (NormalizedDyadicWeight.plus χ T d ((q*w.2.2.val:ℕ):ℝ) (primal v))
            (MultidimensionalPoisson.latticePoint 3 (((q*w.2.2.val:ℕ):ℝ)⁻¹) (octant e (HActualMellin.frequency w)))) := by ring
    _ = _ := by push_cast;rw [← hw];ring

/-- The genuine minus arithmetic cancels both character parity factors. -/
theorem minus_arithmetic_octant {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (e : Signs) (n : PositiveFrequency) :
    ActualMinusPhysicalSum.arithmetic (r := r) χ (octant e n)=
      (if (n 0).val.Coprime r then CompleteCharacterSumH.H χ (n 0).val (n 1).val
        ((n 2).val*(↑(-(signProduct q e)):ZMod q)) r else 0)*
        ZMod.stdAddChar (((-(octant e n) 0*(octant e n) 1*(octant e n) 2:ℤ):ZMod (q*r)))/
          ((q:ℂ)*((q*r:ℕ):ℂ)^2) := by
  rw [ActualMinusPhysicalSum.arithmetic,StationaryRemainderArithmetic.factor_eq_H χ hχ]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Int.natAbs_neg,Int.cast_neg]
  rw [H_minus_octant,show (octant e n 0).natAbs=(n 0).val from natAbs_signed _ _]
  have hh := HWeightedPoisson.character_neg_one_sq χ
  calc
    _ = (χ (-1)*χ (-1))*
      ((if (n 0).val.Coprime r then CompleteCharacterSumH.H χ (n 0).val (n 1).val
        ((n 2).val*(↑(-(signProduct q e)):ZMod q)) r else 0)*
        ZMod.stdAddChar (((-(octant e n) 0*(octant e n) 1*(octant e n) 2:ℤ):ZMod (q*r)))/
          ((q:ℂ)*((q*r:ℕ):ℂ)^2)) := by ring
    _ = _ := by rw [hh,one_mul]

/-- Exact negative-first-frequency arithmetic, phase and Fourier normalization. -/
theorem minus_term_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (T d : ℝ) (v : Index) (e : Signs) (w : GlobalHSeries.Index) :
    ActualMinusPhysicalSum.term χ T d v e w=
      HActualMellin.sampledMinus χ T d (primal v) e
        (ActualScaledPhaseBound.cutoff (RescaledFourierProfile.physicalScales q (dual v) (modulus v))
          DyadicFourierCutoff.modulusWindow) w / ((q:ℂ)*(modulus v:ℂ)^2) := by
  let : NeZero w.2.2.val := ⟨w.2.2.ne_zero⟩
  rw [ActualMinusPhysicalSum.term,minus_arithmetic_octant χ hχ,
    frequency_eq,StationaryRemainderRange.modulus_eq]
  unfold HActualMellin.sampledMinus HOctantPoisson.minusTerm
  have hw := window_ratio (q := q) v w
  rw [StationaryRemainderRange.modulus_eq] at hw
  push_cast at hw
  calc
    _ = ((StationaryRemainderRange.cutoff q (dual v) (modulus v) w:ℂ)/
        ((q:ℂ)*((q*w.2.2.val:ℕ):ℂ)^2))*
        ((if (HActualMellin.frequency w 0).val.Coprime w.2.2.val then
          CompleteCharacterSumH.H χ (HActualMellin.frequency w 0).val (HActualMellin.frequency w 1).val
            ((HActualMellin.frequency w 2).val*(↑(-(signProduct q e)):ZMod q)) w.2.2.val else 0)*
          ZMod.stdAddChar ((-(octant e (HActualMellin.frequency w)) 0*
            (octant e (HActualMellin.frequency w)) 1*(octant e (HActualMellin.frequency w)) 2:ℤ):ZMod (q*w.2.2.val))*
          𝓕 (NormalizedDyadicWeight.minus χ T d ((q*w.2.2.val:ℕ):ℝ) (primal v))
            (MultidimensionalPoisson.latticePoint 3 (((q*w.2.2.val:ℕ):ℝ)⁻¹) (octant e (HActualMellin.frequency w)))) := by ring
    _ = _ := by push_cast;rw [← hw];ring

end DirichletWeylBound.ActualPhysicalSampling
