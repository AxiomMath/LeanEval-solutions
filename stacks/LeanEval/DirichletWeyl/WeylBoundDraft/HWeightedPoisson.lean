module

public import LeanEval.DirichletWeyl.WeylBoundDraft.NormalizedDyadicWeight
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompleteCharacterSumH

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.HWeightedPoisson

open Complex MeasureTheory MultidimensionalPoisson KloostermanPoisson
open CompleteCharacterSumH
open scoped FourierTransform

abbrev Frequency := Fin 3 → ℤ

def plusDual {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (T d : ℝ) (n : DyadicSeries.Scale) (m : Frequency) : ℂ :=
  CompleteCharacterSum.completeSum χ (m 0 : ZMod (q*r)) (m 1) (m 2)*
    𝓕 (NormalizedDyadicWeight.plus χ T d ((q*r:ℕ):ℝ) n)
      (latticePoint 3 (((q*r:ℕ):ℝ)⁻¹) m)

def minusDual {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (T d : ℝ) (n : DyadicSeries.Scale) (m : Frequency) : ℂ :=
  (χ (-1)*CompleteCharacterSum.completeSum χ (-(m 0 : ZMod (q*r))) (m 1) (m 2))*
    𝓕 (NormalizedDyadicWeight.minus χ T d ((q*r:ℕ):ℝ) n)
      (latticePoint 3 (((q*r:ℕ):ℝ)⁻¹) m)

/-- The positive cubic phase removed from G, retaining the exact complement support. -/
def plusH {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (T d : ℝ) (n : DyadicSeries.Scale) (m : Frequency) : ℂ :=
  (if (m 0).natAbs.Coprime r then H χ (m 0) (m 1) (m 2) r else 0)*
    ZMod.stdAddChar ((m 0*m 1*m 2 : ℤ) : ZMod (q*r))*
    𝓕 (NormalizedDyadicWeight.plus χ T d ((q*r:ℕ):ℝ) n)
      (latticePoint 3 (((q*r:ℕ):ℝ)⁻¹) m)

/-- Negative first H frequency and negative cubic phase in the minus formula. -/
def minusH {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (T d : ℝ) (n : DyadicSeries.Scale) (m : Frequency) : ℂ :=
  (if (m 0).natAbs.Coprime r then H χ (-(m 0)) (m 1) (m 2) r else 0)*
    ZMod.stdAddChar ((-(m 0)*m 1*m 2 : ℤ) : ZMod (q*r))*
    𝓕 (NormalizedDyadicWeight.minus χ T d ((q*r:ℕ):ℝ) n)
      (latticePoint 3 (((q*r:ℕ):ℝ)⁻¹) m)

theorem phase_cancel {c : ℕ} [NeZero c] (u : ZMod c) :
    ZMod.stdAddChar (-u)*ZMod.stdAddChar u = (1:ℂ) := by
  rw [← AddChar.map_add_eq_mul,neg_add_cancel,AddChar.map_zero_eq_one]

theorem character_neg_one_sq {q : ℕ} (χ : DirichletCharacter ℂ q) : χ (-1)*χ (-1)=1 := by
  rw [← map_mul]
  simp

/-- Exact pointwise positive-phase arithmetic normalization. -/
theorem plusH_eq {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (T d : ℝ) (n : DyadicSeries.Scale) (m : Frequency) :
    plusH (r := r) χ T d n m = (((q*r:ℕ):ℂ)*(q:ℂ))*χ (-1)*plusDual (r := r) χ T d n m := by
  unfold plusH
  rw [indicator_H_int_eq_completeSum χ hχ]
  have he := phase_cancel ((m 0*m 1*m 2 : ℤ) : ZMod (q*r))
  have he' : ZMod.stdAddChar (((-(m 0)*m 1*m 2):ℤ):ZMod (q*r))*
      ZMod.stdAddChar (((m 0*m 1*m 2):ℤ):ZMod (q*r)) = (1:ℂ) := by
    simpa only [Int.cast_neg,Int.cast_mul,neg_mul] using he
  unfold plusDual
  calc
    _ = (((q*r:ℕ):ℂ)*(q:ℂ))*χ (-1)*
      (CompleteCharacterSum.completeSum χ (m 0 : ZMod (q*r)) (m 1) (m 2)*
      𝓕 (NormalizedDyadicWeight.plus χ T d ((q*r:ℕ):ℝ) n) (latticePoint 3 (((q*r:ℕ):ℝ)⁻¹) m))*
      (ZMod.stdAddChar (((-(m 0)*m 1*m 2):ℤ):ZMod (q*r))*
       ZMod.stdAddChar (((m 0*m 1*m 2):ℤ):ZMod (q*r))) := by ring
    _ = _ := by rw [he',mul_one]

/-- The two chi(-1) factors cancel exactly in the actual minus normalization. -/
theorem minusH_eq {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (T d : ℝ) (n : DyadicSeries.Scale) (m : Frequency) :
    minusH (r := r) χ T d n m = (((q*r:ℕ):ℂ)*(q:ℂ))*minusDual (r := r) χ T d n m := by
  have h := indicator_H_int_eq_completeSum (r := r) χ hχ (-(m 0)) (m 1) (m 2)
  simp only [Int.natAbs_neg,neg_neg,Int.cast_neg] at h
  unfold minusH
  rw [h]
  have he := phase_cancel (((-(m 0)*m 1*m 2):ℤ):ZMod (q*r))
  have he' : ZMod.stdAddChar (((m 0*m 1*m 2):ℤ):ZMod (q*r))*
      ZMod.stdAddChar (((-(m 0)*m 1*m 2):ℤ):ZMod (q*r)) = (1:ℂ) := by
    simpa only [Int.cast_neg,Int.cast_mul,neg_mul,neg_neg] using he
  unfold minusDual
  calc
    _ = (((q*r:ℕ):ℂ)*(q:ℂ))*(χ (-1)*
      CompleteCharacterSum.completeSum χ (-(m 0 : ZMod (q*r))) (m 1) (m 2))*
      𝓕 (NormalizedDyadicWeight.minus χ T d ((q*r:ℕ):ℝ) n) (latticePoint 3 (((q*r:ℕ):ℝ)⁻¹) m)*
      (ZMod.stdAddChar (((m 0*m 1*m 2):ℤ):ZMod (q*r))*
       ZMod.stdAddChar (((-(m 0)*m 1*m 2):ℤ):ZMod (q*r))) := by ring
    _ = _ := by rw [he',mul_one]; ring

theorem summable_norm_plusH {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) {T d : ℝ} (hT : 0 < T) (hd : 0 < d) (n : DyadicSeries.Scale) :
    Summable (fun m => ‖plusH (r := r) χ T d n m‖) := by
  have h := (NormalizedDyadicWeight.absolute_summability_plus (r := r) χ hT hd n).2
  simpa only [plusH_eq χ hχ,norm_mul,plusDual] using h.mul_left ‖(((q*r:ℕ):ℂ)*(q:ℂ))*χ (-1)‖

theorem summable_norm_minusH {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) {T d : ℝ} (hT : 0 < T) (hd : 0 < d) (n : DyadicSeries.Scale) :
    Summable (fun m => ‖minusH (r := r) χ T d n m‖) := by
  have h := (NormalizedDyadicWeight.absolute_summability_minus (r := r) χ hT hd n).2
  simpa only [minusH_eq χ hχ,norm_mul,minusDual] using h.mul_left ‖(((q*r:ℕ):ℂ)*(q:ℂ))‖

/-- Genuine full normalized plus Poisson formula rewritten into the original H-series data. -/
theorem poisson_plus_H {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) {T d : ℝ} (hT : 0 < T) (hd : 0 < d) (n : DyadicSeries.Scale) :
    (((q*r:ℕ):ℂ)*(q:ℂ))*
      (∑' m : Frequency, weightPlus (r := r) χ (frequencyVector m)*
        NormalizedDyadicWeight.plus χ T d ((q*r:ℕ):ℝ) n (latticePoint 3 1 m)) =
      χ (-1)*∑' m, plusH (r := r) χ T d n m := by
  rw [NormalizedDyadicWeight.poisson_plus χ hT hd n]
  simp_rw [plusH_eq χ hχ]
  rw [tsum_mul_left]
  have hh := character_neg_one_sq χ
  unfold plusDual
  calc
    _ = _ := by linear_combination -( (((q*r:ℕ):ℂ)*(q:ℂ))*
      (∑' m : Frequency, CompleteCharacterSum.completeSum χ (m 0 : ZMod (q*r)) (m 1) (m 2)*
      𝓕 (NormalizedDyadicWeight.plus χ T d ((q*r:ℕ):ℝ) n) (latticePoint 3 (((q*r:ℕ):ℝ)⁻¹) m)))*hh

/-- Genuine full normalized minus Poisson formula with all phases and signs retained. -/
theorem poisson_minus_H {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) {T d : ℝ} (hT : 0 < T) (hd : 0 < d) (n : DyadicSeries.Scale) :
    (((q*r:ℕ):ℂ)*(q:ℂ))*
      (∑' m : Frequency, weightMinus (r := r) χ (frequencyVector m)*
        NormalizedDyadicWeight.minus χ T d ((q*r:ℕ):ℝ) n (latticePoint 3 1 m)) =
      ∑' m, minusH (r := r) χ T d n m := by
  rw [NormalizedDyadicWeight.poisson_minus χ hT hd n]
  simp_rw [minusH_eq χ hχ]
  rw [tsum_mul_left]
  rfl

end DirichletWeylBound.HWeightedPoisson
