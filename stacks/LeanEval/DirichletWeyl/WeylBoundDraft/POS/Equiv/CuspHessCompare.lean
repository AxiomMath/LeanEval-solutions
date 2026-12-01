module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaCoordinates

set_option maxSynthPendingDepth 3

/-!
# Comparison of the majorant at nearby points of the upper half plane
-/

@[expose] public section

noncomputable section
namespace DirichletWeylBound.POS.CuspSplit
open UpperHalfPlane

/-- The majorant at `z` is bounded by a constant multiple of the majorant at a hyperbolically close `z'`. -/
theorem majorant_le_comparison (z z' : ℍ) (h1 : |z.re - z'.re| ≤ z'.im) (h2 : z.im ≤ 2 * z'.im)
    (h3 : z'.im ≤ 2 * z.im) (p : Fin 3 → ℝ) :
    TernaryThetaMajorant.majorant z p ≤ 100 * TernaryThetaMajorant.majorant z' p := by
  rw [DirichletWeylBound.TernaryThetaCoordinates.majorant_coordinates,
    DirichletWeylBound.TernaryThetaCoordinates.majorant_coordinates]
  have hy' : 0 < z'.im := z'.im_pos
  have hy : 0 < z.im := z.im_pos
  set y := z.im with hydef
  set y' := z'.im with hy'def
  set x := z.re with hxdef
  set x' := z'.re with hx'def
  clear_value y y' x x'
  generalize p 0 = p0
  generalize p 1 = p1
  generalize p 2 = p2
  set t := x - x' with ht
  have hx2 : x = x' + t := by rw [ht]; ring
  set r := t / y' with hr
  have ht2 : t = r * y' := by rw [hr]; field_simp
  have hr1 : r ^ 2 ≤ 1 := by
    have : |r| ≤ 1 := by
      rw [hr, abs_div, abs_of_pos hy', div_le_one hy']; exact h1
    nlinarith [abs_nonneg r, sq_abs r]
  set A := p0 - x' * p2 with hA
  set B := y' * p2 with hB
  set C := (p1 + 2 * x' * p0 - x' ^ 2 * p2) / y' with hC
  set D := C + 2 * r * A - r ^ 2 * B with hD
  have hS : p1 + 2 * x' * p0 - x' ^ 2 * p2 = y' * C := by rw [hC]; field_simp
  have hs : p1 + 2 * x * p0 - x ^ 2 * p2 = y' * D := by
    have : p1 + 2 * x * p0 - x ^ 2 * p2 = (p1 + 2 * x' * p0 - x' ^ 2 * p2) + 2 * t * A - t ^ 2 * p2 := by
      rw [hx2, hA]; ring
    rw [this, hS, hD, ht2, hA, hB]; ring
  have ha : p0 - x * p2 = A - r * B := by
    rw [hx2, hA, hB, ht2]; ring
  rw [hs, ha]
  clear_value D C B A r t
  have hD2 : D ^ 2 ≤ 3 * (C ^ 2 + 4 * A ^ 2 + B ^ 2) := by
    have e1 : (2 * r * A) ^ 2 ≤ 4 * A ^ 2 := by nlinarith [sq_nonneg A]
    have e2 : (r ^ 2 * B) ^ 2 ≤ B ^ 2 := by
      have : (r ^ 2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg r]
      nlinarith [sq_nonneg B]
    have e5 : ∀ a b c : ℝ, (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
      intro a b c; nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]
    have := e5 C (2 * r * A) (-(r ^ 2 * B))
    rw [hD, sub_eq_add_neg]
    nlinarith [this]
  have hyy : y' ^ 2 ≤ 4 * y ^ 2 := by
    have := pow_le_pow_left₀ hy'.le h3 2; linarith
  have hyy2 : y ^ 2 ≤ 4 * y' ^ 2 := by
    have := pow_le_pow_left₀ hy.le h2 2; linarith
  have t2 : (y' * D) ^ 2 / (2 * y ^ 2) ≤ 2 * D ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right hyy (sq_nonneg D)
    rw [mul_pow]; linarith
  have t1 : (A - r * B) ^ 2 ≤ 2 * A ^ 2 + 2 * B ^ 2 := by
    have h5 := sq_nonneg (A + r * B)
    have h6 := mul_le_mul_of_nonneg_right hr1 (sq_nonneg B)
    have h7 : (r * B) ^ 2 = r ^ 2 * B ^ 2 := by ring
    have h8 : (A - r * B) ^ 2 = 2 * A ^ 2 + 2 * (r * B) ^ 2 - (A + r * B) ^ 2 := by ring
    rw [h8]; linarith
  have t3 : y ^ 2 * p2 ^ 2 / 2 ≤ 4 * B ^ 2 / 2 := by
    have : y ^ 2 * p2 ^ 2 ≤ 4 * B ^ 2 := by
      have h9 := mul_le_mul_of_nonneg_right hyy2 (sq_nonneg p2)
      rw [hB, mul_pow]; linarith
    linarith
  have e3 : (p1 + 2 * x' * p0 - x' ^ 2 * p2) ^ 2 / (2 * y' ^ 2) = C ^ 2 / 2 := by
    rw [hS]; field_simp
  have e4 : y' ^ 2 * p2 ^ 2 / 2 = B ^ 2 / 2 := by rw [hB]; ring
  rw [e3, e4]
  have := sq_nonneg A
  have := sq_nonneg B
  have := sq_nonneg C
  linarith

end DirichletWeylBound.POS.CuspSplit
