module

public import Mathlib.Algebra.QuadraticAlgebra.NormDeterminant
public import Mathlib.Algebra.Order.Round
public import Mathlib.Data.Rat.Floor
public import Mathlib.RingTheory.EuclideanDomain
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Polyrith

@[expose] public section

/-!
The Eisenstein integers, represented as `QuadraticAlgebra ℤ (-1) 1`.  If `θ` is the
second basis vector, then `θ² = θ - 1`; its norm is `x² + xy + y²`.  The Euclidean
division below rounds in the hexagonal lattice.  The construction is adapted to this quadratic
form from the smart-rounding argument in LeanPool's Ramanujan--Nagell development.
-/

namespace Submission

open QuadraticAlgebra

abbrev EisensteinInt : Type := QuadraticAlgebra ℤ (-1) 1

namespace EisensteinInt

lemma norm_eq (x y : ℤ) :
    QuadraticAlgebra.norm (⟨x, y⟩ : EisensteinInt) = x ^ 2 + x * y + y ^ 2 := by
  rw [QuadraticAlgebra.norm_def]
  ring

lemma four_norm_eq (z : EisensteinInt) :
    4 * QuadraticAlgebra.norm z = (2 * z.re + z.im) ^ 2 + 3 * z.im ^ 2 := by
  rw [QuadraticAlgebra.norm_def]
  ring

lemma norm_nonneg (z : EisensteinInt) : 0 ≤ QuadraticAlgebra.norm z := by
  have h := four_norm_eq z
  have h1 : 0 ≤ (2 * z.re + z.im) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ 3 * z.im ^ 2 := by positivity
  linarith

lemma norm_eq_zero_iff (z : EisensteinInt) : QuadraticAlgebra.norm z = 0 ↔ z = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ QuadraticAlgebra.norm_zero⟩
  have h4 := four_norm_eq z
  rw [h] at h4
  have him : z.im = 0 := by
    nlinarith [sq_nonneg (2 * z.re + z.im), sq_nonneg z.im]
  have hre : z.re = 0 := by nlinarith [h4, him, sq_nonneg z.re]
  exact QuadraticAlgebra.ext hre him

lemma norm_pos {z : EisensteinInt} (hz : z ≠ 0) : 0 < QuadraticAlgebra.norm z := by
  rcases lt_or_eq_of_le (norm_nonneg z) with h | h
  · exact h
  · exact absurd ((norm_eq_zero_iff z).mp h.symm) hz

lemma mul_star_eq_norm (b : EisensteinInt) :
    b * star b = ((QuadraticAlgebra.norm b : ℤ) : EisensteinInt) := by
  apply QuadraticAlgebra.ext
  · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_star,
      QuadraticAlgebra.im_star, QuadraticAlgebra.re_intCast,
      QuadraticAlgebra.norm_def, Int.cast_id]
    ring
  · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.re_star,
      QuadraticAlgebra.im_star, QuadraticAlgebra.im_intCast]
    ring

lemma norm_mul_remainder_eq (a b q : EisensteinInt) (hb : b ≠ 0) :
    QuadraticAlgebra.norm b * QuadraticAlgebra.norm (a - b * q) =
      QuadraticAlgebra.norm
        (a * star b - ((QuadraticAlgebra.norm b : ℤ) : EisensteinInt) * q) := by
  have hpos : 0 < QuadraticAlgebra.norm b := norm_pos hb
  have hne : QuadraticAlgebra.norm b ≠ 0 := hpos.ne'
  have hkey :
      ((QuadraticAlgebra.norm b : ℤ) : EisensteinInt) * (a - b * q) =
        b * (a * star b - ((QuadraticAlgebra.norm b : ℤ) : EisensteinInt) * q) := by
    have hstar := mul_star_eq_norm b
    calc
      ((QuadraticAlgebra.norm b : ℤ) : EisensteinInt) * (a - b * q) =
          (b * star b) * (a - b * q) := by rw [hstar]
      _ = b * (a * star b - (b * star b) * q) := by ring
      _ = b * (a * star b - ((QuadraticAlgebra.norm b : ℤ) : EisensteinInt) * q) := by
        rw [hstar]
  have hnorm := congrArg QuadraticAlgebra.norm hkey
  rw [map_mul, map_mul, QuadraticAlgebra.norm_intCast] at hnorm
  have hsquare : (QuadraticAlgebra.norm b) ^ 2 =
      QuadraticAlgebra.norm b * QuadraticAlgebra.norm b := sq _
  have hcancel : QuadraticAlgebra.norm b *
        (QuadraticAlgebra.norm b * QuadraticAlgebra.norm (a - b * q)) =
      QuadraticAlgebra.norm b * QuadraticAlgebra.norm
        (a * star b - ((QuadraticAlgebra.norm b : ℤ) : EisensteinInt) * q) := by
    rwa [← mul_assoc, ← hsquare]
  exact mul_left_cancel₀ hne hcancel

/-- The nearest Eisenstein integer, using successive rounding in the two lattice directions. -/
noncomputable def quotient (a b : EisensteinInt) : EisensteinInt :=
  let N : ℤ := QuadraticAlgebra.norm b
  if N = 0 then 0
  else
    let s : EisensteinInt := a * star b
    let n : ℤ := round ((s.im : ℚ) / N)
    let m : ℤ := round ((2 * (s.re : ℚ) + s.im - N * n) / (2 * N))
    ⟨m, n⟩

noncomputable def remainder (a b : EisensteinInt) : EisensteinInt :=
  a - b * quotient a b

@[simp] lemma quotient_zero (a : EisensteinInt) : quotient a 0 = 0 := by
  unfold quotient
  simp

lemma quotient_mul_add_remainder_eq (a b : EisensteinInt) :
    b * quotient a b + remainder a b = a := by
  unfold remainder
  ring

lemma square_le_of_round {N w : ℤ} {r : ℚ} (h2N : (0 : ℚ) < 2 * N)
    (habs : |r| ≤ 1 / 2) (heq : r * (2 * N) = ((w : ℤ) : ℚ)) : w ^ 2 ≤ N ^ 2 := by
  have habsw : |((w : ℤ) : ℚ)| ≤ N := by
    rw [← heq, abs_mul, abs_of_pos h2N]
    have h := mul_le_mul_of_nonneg_right habs h2N.le
    linarith
  have hsquare : ((w : ℤ) : ℚ) ^ 2 ≤ (N : ℚ) ^ 2 := by
    rw [(sq_abs ((w : ℤ) : ℚ)).symm]
    exact sq_le_sq' (by linarith [abs_nonneg ((w : ℤ) : ℚ)]) habsw
  exact_mod_cast hsquare

lemma sixteen_norm_remainder_le (a b : EisensteinInt) (hb : b ≠ 0) :
    16 * QuadraticAlgebra.norm (remainder a b) ≤ 7 * QuadraticAlgebra.norm b := by
  set N := QuadraticAlgebra.norm b with hN
  have hNpos : 0 < N := norm_pos hb
  have hNne : N ≠ 0 := hNpos.ne'
  set s : EisensteinInt := a * star b with hs
  set n : ℤ := round ((s.im : ℚ) / N) with hn
  set m : ℤ := round ((2 * (s.re : ℚ) + s.im - N * n) / (2 * N)) with hm
  have hquotient : quotient a b = (⟨m, n⟩ : EisensteinInt) := by
    change (if QuadraticAlgebra.norm b = 0 then (0 : EisensteinInt) else _) = _
    rw [if_neg hNne]
  set u : ℤ := s.re - N * m with hu
  set v : ℤ := s.im - N * n with hv
  have hNratpos : (0 : ℚ) < N := by exact_mod_cast hNpos
  have hNratne : (N : ℚ) ≠ 0 := hNratpos.ne'
  have h2Nratpos : (0 : ℚ) < 2 * N := by linarith
  have hvbound : (2 * v) ^ 2 ≤ N ^ 2 :=
    square_le_of_round h2Nratpos (abs_sub_round ((s.im : ℚ) / N))
      (by rw [← hn]; push_cast [hv]; field_simp)
  have huvbound : (2 * u + v) ^ 2 ≤ N ^ 2 :=
    square_le_of_round h2Nratpos
      (abs_sub_round ((2 * (s.re : ℚ) + s.im - N * n) / (2 * N)))
      (by rw [← hm]; push_cast [hu, hv]; field_simp; ring)
  have hchain : N * QuadraticAlgebra.norm (remainder a b) =
      u ^ 2 + u * v + v ^ 2 := by
    unfold remainder
    rw [hquotient]
    have h := norm_mul_remainder_eq a b (⟨m, n⟩ : EisensteinInt) hb
    rw [h]
    have hre :
        (a * star b - ((N : ℤ) : EisensteinInt) * (⟨m, n⟩ : EisensteinInt)).re = u := by
      change s.re - (((N : ℤ) : EisensteinInt) * (⟨m, n⟩ : EisensteinInt)).re = u
      push_cast [hu]
      change s.re - (N * m + (-1) * 0 * n) = s.re - N * m
      ring
    have him :
        (a * star b - ((N : ℤ) : EisensteinInt) * (⟨m, n⟩ : EisensteinInt)).im = v := by
      change s.im - (((N : ℤ) : EisensteinInt) * (⟨m, n⟩ : EisensteinInt)).im = v
      push_cast [hv]
      change s.im - (N * n + 0 * m + 1 * 0 * n) = s.im - N * n
      ring
    rw [QuadraticAlgebra.norm_def, hre, him]
    ring
  have hbound : 16 * (u ^ 2 + u * v + v ^ 2) ≤ 7 * N ^ 2 := by
    nlinarith [hvbound, huvbound]
  nlinarith [hchain, hbound, hNpos, sq N]

noncomputable def normMeasure (a : EisensteinInt) : ℕ :=
  Int.natAbs (QuadraticAlgebra.norm a)

lemma norm_remainder_lt (a : EisensteinInt) {b : EisensteinInt} (hb : b ≠ 0) :
    normMeasure (remainder a b) < normMeasure b := by
  unfold normMeasure
  have hNpos : 0 < QuadraticAlgebra.norm b := norm_pos hb
  have hrnonneg : 0 ≤ QuadraticAlgebra.norm (remainder a b) := norm_nonneg _
  have hbound := sixteen_norm_remainder_le a b hb
  have hrlt : QuadraticAlgebra.norm (remainder a b) < QuadraticAlgebra.norm b := by
    linarith
  zify
  rwa [abs_of_nonneg hrnonneg, abs_of_nonneg hNpos.le]

lemma norm_mul_left_not_lt (a : EisensteinInt) {b : EisensteinInt} (hb : b ≠ 0) :
    ¬ normMeasure (a * b) < normMeasure a := by
  unfold normMeasure
  have hNpos : 0 < QuadraticAlgebra.norm b := norm_pos hb
  have hanonneg : 0 ≤ QuadraticAlgebra.norm a := norm_nonneg a
  have hab : QuadraticAlgebra.norm (a * b) =
      QuadraticAlgebra.norm a * QuadraticAlgebra.norm b := map_mul _ _ _
  have habnonneg : 0 ≤ QuadraticAlgebra.norm (a * b) :=
    hab ▸ mul_nonneg hanonneg hNpos.le
  intro h
  zify at h
  rw [abs_of_nonneg habnonneg, abs_of_nonneg hanonneg, hab] at h
  nlinarith [hanonneg, hNpos]

noncomputable instance instEuclideanDomain : EuclideanDomain EisensteinInt where
  quotient := quotient
  quotient_zero := quotient_zero
  remainder := remainder
  quotient_mul_add_remainder_eq := quotient_mul_add_remainder_eq
  r := fun a b => normMeasure a < normMeasure b
  r_wellFounded := (measure normMeasure).wf
  remainder_lt := norm_remainder_lt
  mul_left_not_lt := norm_mul_left_not_lt

end EisensteinInt

end Submission
