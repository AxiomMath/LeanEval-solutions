module

public import LeanEval.Ore.Lie.GLNielsen.InvFrev
public import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Algebra of the monic reciprocal `frev` (P2 helper)
-/

public section

namespace CFSG.LeanEval.Ore.GLNielsen

open Polynomial CFSG.LeanEval.Ore.SUn.Small2

variable {K : Type*} [Field K]

theorem frev_mul {p q : K[X]} (hp : p.coeff 0 ≠ 0) (hq : q.coeff 0 ≠ 0) :
    frev (p * q) = frev p * frev q := by
  unfold frev
  rw [Polynomial.mul_coeff_zero, Polynomial.reverse_mul_of_domain, mul_inv, C_mul]
  ring

theorem coeff_zero_frev {f : K[X]} (hm : f.Monic) (h0 : f.coeff 0 ≠ 0) : (frev f).coeff 0 = (f.coeff 0)⁻¹ := by
  unfold frev
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_zero_reverse, hm.leadingCoeff]; simp

theorem frev_monic {f : K[X]} (hm : f.Monic) (h0 : f.coeff 0 ≠ 0) : (frev f).Monic := by
  unfold frev
  rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, leadingCoeff_C, Polynomial.reverse_leadingCoeff,
    Polynomial.trailingCoeff, natTrailingDegree_zero_of h0]
  exact inv_mul_cancel₀ h0

theorem frev_natDegree {f : K[X]} (h0 : f.coeff 0 ≠ 0) : (frev f).natDegree = f.natDegree := by
  unfold frev
  rw [Polynomial.natDegree_C_mul (inv_ne_zero h0), Polynomial.reverse_natDegree,
    natTrailingDegree_zero_of h0]; rfl

theorem frev_frev {f : K[X]} (hm : f.Monic) (h0 : f.coeff 0 ≠ 0) : frev (frev f) = f := by
  have h1 : (frev f).coeff 0 = (f.coeff 0)⁻¹ := coeff_zero_frev hm h0
  have e : frev (frev f) = C ((frev f).coeff 0)⁻¹ * (frev f).reverse := rfl
  have : (frev f).reverse = C (f.coeff 0)⁻¹ * f.reverse.reverse := by
    unfold frev
    rw [Polynomial.reverse_mul_of_domain, Polynomial.reverse_C]
  rw [e, h1, this, reverse_reverse_of h0, inv_inv, ← mul_assoc, ← C_mul, mul_inv_cancel₀ h0]; simp

theorem frev_X_sub_C {a : K} (ha : a ≠ 0) : frev (X - C a) = X - C a⁻¹ := by
  have hm : (X - C a).Monic := monic_X_sub_C a
  have hd : (X - C a).natDegree = 1 := natDegree_X_sub_C a
  have h0 : (X - C a).coeff 0 = -a := by simp
  ext n
  unfold frev
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_reverse, hd, h0]
  rcases n with _ | _ | n
  · rw [Polynomial.revAt_le (by omega)]; simp [coeff_X, coeff_C]
  · rw [Polynomial.revAt_le (by omega)]; simp [coeff_X, coeff_C, ha]
  · rw [Polynomial.revAt_eq_self_of_lt (by omega),
      Polynomial.coeff_eq_zero_of_natDegree_lt (show (X - C a).natDegree < n + 1 + 1 by omega)]
    simp [coeff_X, coeff_C]

theorem eval_frev_ne {h : K[X]} (h0 : h.coeff 0 ≠ 0) {x : K} (hx : x ≠ 0) :
    (frev h).eval x ≠ 0 ↔ h.eval x⁻¹ ≠ 0 := by
  haveI : Invertible x⁻¹ := invertibleOfNonzero (inv_ne_zero hx)
  have key := Polynomial.eval₂_reverse_mul_pow (RingHom.id K) (x⁻¹) h
  rw [invOf_eq_inv, inv_inv] at key
  simp only [Polynomial.eval₂_id] at key
  have hfr : (frev h).eval x = (h.coeff 0)⁻¹ * h.reverse.eval x := by
    unfold frev; rw [eval_mul, eval_C]
  have hpow : (x⁻¹) ^ h.natDegree ≠ 0 := pow_ne_zero _ (inv_ne_zero hx)
  rw [hfr, ← key]
  simp only [ne_eq, mul_eq_zero, inv_eq_zero, h0, hpow, false_or, or_false]

end CFSG.LeanEval.Ore.GLNielsen
