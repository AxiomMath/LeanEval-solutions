module

public import LeanEval.DirichletWeyl.WeylBoundDraft.HOctantPoisson
public import LeanEval.DirichletWeyl.WeylBoundDraft.GlobalHSeries

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex
namespace DirichletWeylBound.StationaryRemainderArithmetic
open CompleteCharacterSumH HOctantPoisson

/-- Literal complete arithmetic coefficient with the external Kuznetsov 1/c normalization. -/
def factor {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q) (m : Frequency) : ℂ :=
  CompleteCharacterSum.completeSum χ (m 0 : ZMod (q*r)) (m 1) (m 2)/((q*r : ℕ) : ℂ)

/-- Exact H-series normalization, including parity, support indicator and cubic phase. -/
lemma factor_eq_H {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (m : Frequency) :
    factor (r := r) χ m=χ (-1)*
      (if (m 0).natAbs.Coprime r then H χ (m 0) (m 1) (m 2) r else 0)*
      ZMod.stdAddChar (((m 0*m 1*m 2 : ℤ) : ZMod (q*r)))/((q : ℂ)*((q*r : ℕ) : ℂ)^2) := by
  have h := indicator_H_int_eq_completeSum (r := r) χ hχ (m 0) (m 1) (m 2)
  have hphase : ZMod.stdAddChar (((-(m 0)*m 1*m 2 : ℤ) : ZMod (q*r)))*
      ZMod.stdAddChar (((m 0*m 1*m 2 : ℤ) : ZMod (q*r)))=1 := by
    simpa only [Int.cast_neg,Int.cast_mul,neg_mul] using HWeightedPoisson.phase_cancel (((m 0*m 1*m 2 : ℤ) : ZMod (q*r)))
  rw [h]
  have hq : (q : ℂ)≠0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hc : ((q*r : ℕ) : ℂ)≠0 := Nat.cast_ne_zero.mpr (mul_ne_zero (NeZero.ne q) (NeZero.ne r))
  calc
    _ = factor (r := r) χ m*(χ (-1)*χ (-1))*
        (ZMod.stdAddChar (((-(m 0)*m 1*m 2 : ℤ) : ZMod (q*r)))*
          ZMod.stdAddChar (((m 0*m 1*m 2 : ℤ) : ZMod (q*r)))) := by
      rw [HWeightedPoisson.character_neg_one_sq,hphase]
      ring
    _ = _ := by unfold factor;field_simp

/-- Elementary complete-sum control; no finite-field cancellation premise. -/
lemma norm_factor_le_one {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (m : Frequency) : ‖factor (r := r) χ m‖≤1 := by
  have hq : (1 : ℝ)≤q := by exact_mod_cast NeZero.pos q
  have hr : (1 : ℝ)≤r := by exact_mod_cast NeZero.pos r
  have hc : (1 : ℝ)≤((q*r : ℕ) : ℝ) := by push_cast; nlinarith
  have hqc : (q : ℝ)≤((q*r : ℕ) : ℝ) := by push_cast;nlinarith
  have hq0 : (0 : ℝ)<q := lt_of_lt_of_le zero_lt_one hq
  have hc0 : (0 : ℝ)<((q*r : ℕ) : ℝ) := lt_of_lt_of_le zero_lt_one hc
  have hh : ‖(if (m 0).natAbs.Coprime r then H χ (m 0) (m 1) (m 2) r else 0)‖≤(q : ℝ)^2 := by
    split_ifs
    · exact GlobalHSeries.norm_H_le χ _ _ _ _
    · simp
  rw [factor_eq_H χ hχ,norm_div,norm_mul,norm_mul,AddChar.norm_apply,mul_one,norm_mul,norm_pow,Complex.norm_natCast,Complex.norm_natCast]
  calc
    _ ≤ (1*(q : ℝ)^2)/((q : ℝ)*((q*r : ℕ) : ℝ)^2) := by gcongr;exact χ.norm_le_one _
    _ ≤ 1 := by
      apply (div_le_iff₀ (by positivity)).mpr
      have hcc : (q : ℝ)≤((q*r : ℕ) : ℝ)^2 := hqc.trans (by nlinarith)
      nlinarith

lemma factor_octant {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (e : Signs) (n : PositiveFrequency) :
    factor (r := r) χ (octant e n)=χ (-1)*
      (if (n 0).val.Coprime r then H χ (n 0).val (n 1).val ((n 2).val*(signProduct q e : ZMod q)) r else 0)*
      ZMod.stdAddChar (((octant e n) 0*(octant e n) 1*(octant e n) 2 : ℤ) : ZMod (q*r))/
      ((q : ℂ)*((q*r : ℕ) : ℂ)^2) := by
  rw [factor_eq_H χ hχ,H_octant]
  rw [show ((octant e n) 0).natAbs=(n 0).val from natAbs_signed _ _]

end DirichletWeylBound.StationaryRemainderArithmetic
