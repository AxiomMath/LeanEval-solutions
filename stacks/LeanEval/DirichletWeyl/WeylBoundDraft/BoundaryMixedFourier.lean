module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryCRTGauss
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryPartialFourierCRT

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BoundaryMixedFourier
open Complex BoundaryPartialFourierDecomposition CompleteCharacterSumCRT

/-- At a nontrivial modulus the transverse row is literally its inverse character. -/
theorem transverse_eq {b : ℕ} (hb : 1 < b) (η : DirichletCharacter ℂ b) (c d : ZMod b) :
    transverse η c d = η⁻¹ c := by
  have : Fact (1 < b) := ⟨hb⟩
  by_cases hc : c=0
  · simp only [transverse, hc, ite_true, (η⁻¹).map_nonunit not_isUnit_zero]
  · simp only [transverse, hc, ite_false]

/-- A genuine mixed CRT row with axis character on the first factor and transverse on the second. -/
def row {a b : ℕ} (h : a.Coprime b) (κ : DirichletCharacter ℂ a)
    (η : DirichletCharacter ℂ b) (c d : ZMod (a*b)) : ℂ :=
  axis κ ((ZMod.chineseRemainder h c).1) ((ZMod.chineseRemainder h d).1) *
  transverse η ((ZMod.chineseRemainder h c).2) ((ZMod.chineseRemainder h d).2)

/-- Exact mixed tensor Fourier value on the integral hyperbola's complementary multiples. -/
theorem multiples {a b : ℕ} [NeZero a] [NeZero b] (h : a.Coprime b) (hb : 1 < b)
    (κ : DirichletCharacter ℂ a) (η : DirichletCharacter ℂ b) (d k : ℤ) :
    BoundaryPartialFourier.value (a*b) (row h κ η)
      ((a:ℤ)*d : ZMod (a*b)) ((b:ℤ)*k : ZMod (a*b)) =
      (gaussSum κ (ZMod.stdAddChar.mulShift (-(k : ZMod a)))/(a:ℂ)) *
        η⁻¹ ((a:ℤ)*d : ZMod b) := by
  unfold row
  rw [BoundaryPartialFourierCRT.tensor h, BoundaryCRTGauss.axis_fourier]
  have ht (c t : ZMod b) : BoundaryPartialFourier.value b (transverse η) c t =
      if t=0 then η⁻¹ c else 0 :=
    BoundaryFourierRows.constant_row _ c (η⁻¹ c) (transverse_eq hb η c) t
  rw [ht]
  simp only [Int.cast_natCast, map_mul, map_natCast, map_intCast, Prod.fst_mul, Prod.snd_mul,
    Prod.fst_natCast, Prod.snd_natCast, Prod.fst_intCast, Prod.snd_intCast,
    ZMod.natCast_self, zero_mul, mul_zero, ite_true]
  rw [← leftCrossUnit_coe h]
  simp only [← mul_assoc, (leftCrossUnit h).inv_mul, one_mul]

/-- The mixed tensor has the exact two complementary divisibility supports. -/
theorem eq_zero {a b : ℕ} [NeZero a] [NeZero b] (h : a.Coprime b)
    (κ : DirichletCharacter ℂ a) (η : DirichletCharacter ℂ b) (c k : ℤ)
    (hbad : ¬(a:ℤ) ∣ c ∨ ¬(b:ℤ) ∣ k) :
    BoundaryPartialFourier.value (a*b) (row h κ η) (c : ZMod (a*b)) (k : ZMod (a*b)) = 0 := by
  unfold row
  rw [BoundaryPartialFourierCRT.tensor h, BoundaryCRTGauss.axis_fourier,
    BoundaryCRTGauss.transverse_fourier]
  simp only [map_intCast, Prod.fst_intCast, Prod.snd_intCast]
  rcases hbad with ha | hb
  · have ha0 : (c : ZMod a) ≠ 0 := fun hz => ha ((ZMod.intCast_zmod_eq_zero_iff_dvd c a).mp hz)
    simp only [ha0, ite_false, zero_mul]
  · have hb0 : (k : ZMod b) ≠ 0 := fun hz => hb ((ZMod.intCast_zmod_eq_zero_iff_dvd k b).mp hz)
    have hk : (↑(rightCrossUnit h)⁻¹ : ZMod b) * (k : ZMod b) ≠ 0 := by
      intro he
      have hh := congrArg (fun z : ZMod b => (↑(rightCrossUnit h) : ZMod b)*z) he
      simp only [← mul_assoc, (rightCrossUnit h).mul_inv, one_mul, mul_zero] at hh
      exact hb0 hh
    simp only [hk, ite_false, ite_self, mul_zero]

/-- Exact evaluation at negative frequency in terms of integral quotients, with both
complementary divisibility conditions displayed. -/
theorem negative_frequency {a b : ℕ} [NeZero a] [NeZero b] (h : a.Coprime b) (hb : 1 < b)
    (κ : DirichletCharacter ℂ a) (η : DirichletCharacter ℂ b) (c k : ℤ) :
    BoundaryPartialFourier.value (a*b) (row h κ η) (c : ZMod (a*b)) (-(k : ZMod (a*b))) =
      if (a:ℤ) ∣ c then if (b:ℤ) ∣ k then
        (gaussSum κ (ZMod.stdAddChar.mulShift (k/(b:ℤ) : ZMod a))/(a:ℂ)) * η⁻¹ (c : ZMod b)
      else 0 else 0 := by
  classical
  by_cases ha : (a:ℤ) ∣ c
  · rw [ite_eq_left ha]
    by_cases hk : (b:ℤ) ∣ k
    · rw [ite_eq_left hk]
      obtain ⟨d,rfl⟩ := ha
      obtain ⟨e,rfl⟩ := hk
      have hh := multiples h hb κ η d (-e)
      have hb0 : (b : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne b
      simpa only [Int.mul_neg, Int.cast_mul, Int.cast_neg, neg_neg,
        Int.mul_ediv_cancel_left _ hb0, mul_neg] using hh
    · rw [ite_eq_right hk]
      have hn : ¬(b:ℤ) ∣ -k := by simpa only [dvd_neg] using hk
      simpa only [Int.cast_neg] using eq_zero h κ η c (-k) (Or.inr hn)
  · rw [ite_eq_right ha]
    simpa only [Int.cast_neg] using eq_zero h κ η c (-k) (Or.inl ha)

end DirichletWeylBound.BoundaryMixedFourier
