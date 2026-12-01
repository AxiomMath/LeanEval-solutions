module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.FieldTheory.Minpoly.Field

/-!
# Regularity of an irreducible-charpoly matrix (S-P2, linear-algebra core)

If `a` has irreducible characteristic polynomial and `X ≠ 0` intertwines `a` with `b`
(`X a = b X`) then `b` has the same characteristic polynomial.
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Regular

open Matrix Polynomial

variable {K : Type} [Field K] {n : Type} [Fintype n] [DecidableEq n]

theorem intertwine_charpoly (a b X : Matrix n n K) (hirr : Irreducible a.charpoly)
    (hX : X ≠ 0) (h : X * a = b * X) : b.charpoly = a.charpoly := by
  have hpow : ∀ k : ℕ, X * a ^ k = b ^ k * X := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, h, ← mul_assoc, ← pow_succ]
  have hpoly : ∀ p : K[X], X * aeval a p = aeval b p * X := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [mul_add, add_mul, hp, hq]
    | monomial k c =>
      simp only [aeval_monomial, Algebra.smul_def]
      rw [← mul_assoc, ← Algebra.commutes, mul_assoc, hpow, ← mul_assoc]
  have hf : aeval b a.charpoly * X = 0 := by
    rw [← hpoly, Matrix.aeval_self_charpoly, mul_zero]
  have hdvd : a.charpoly ∣ b.charpoly := by
    by_contra hnd
    obtain ⟨u, v, huv⟩ := (Irreducible.coprime_iff_not_dvd hirr).2 hnd
    have h1 := congrArg (fun p => aeval b p * X) huv
    simp only [map_add, map_mul, map_one, Matrix.aeval_self_charpoly, mul_zero, add_zero,
      add_mul, one_mul] at h1
    apply hX
    rw [← h1, mul_assoc, hf, mul_zero]
  have e := Polynomial.eq_of_monic_of_dvd_of_natDegree_le (Matrix.charpoly_monic a) (Matrix.charpoly_monic b) hdvd (by simp [Matrix.charpoly_natDegree_eq_dim])
  exact e

/-- `c X a = X` has only the trivial solution when `a` has irreducible characteristic polynomial
and `c⁻¹` does not share it.  (For `U`: `c = a†`; for `U⁻`: `c = b`, `a = b†`.) -/
theorem no_fixed (a c X : Matrix n n K) (hirr : Irreducible a.charpoly) (hc : IsUnit c)
    (hne : c⁻¹.charpoly ≠ a.charpoly) (h : c * X * a = X) : X = 0 := by
  by_contra hX
  have h2 : X * a = c⁻¹ * X := by
    have hd : IsUnit c.det := (Matrix.isUnit_iff_isUnit_det c).1 hc
    have := Matrix.nonsing_inv_mul c hd
    calc X * a = (c⁻¹ * c) * (X * a) := by rw [this, one_mul]
      _ = c⁻¹ * (c * X * a) := by simp only [Matrix.mul_assoc]
      _ = c⁻¹ * X := by rw [h]
  exact hne (intertwine_charpoly a c⁻¹ X hirr hX h2)

/-- Single-eigenvalue version of `no_fixed`: if `a = λ + (nilpotent)`, `c = λ' + (nilpotent)`
and `λ' λ ≠ 1` then `c X a = X` has only the trivial solution. -/
theorem no_fixed_nilp (a c X : Matrix n n K) (l l' : K) (ha : IsNilpotent (a - l • (1 : Matrix n n K)))
    (hc : IsNilpotent (c - l' • (1 : Matrix n n K))) (hμ : l' * l ≠ 1) (h : c * X * a = X) :
    X = 0 := by
  set Na := a - l • (1 : Matrix n n K) with hNa
  set Nc := c - l' • (1 : Matrix n n K) with hNc
  let L : Module.End K (Matrix n n K) := LinearMap.mulLeft K Nc
  let R : Module.End K (Matrix n n K) := LinearMap.mulRight K Na
  have hLn : IsNilpotent L := by
    obtain ⟨k, hk⟩ := hc
    refine ⟨k, ?_⟩
    simp only [L, LinearMap.pow_mulLeft, hk]
    ext1 Y; simp
  have hRn : IsNilpotent R := by
    obtain ⟨k, hk⟩ := ha
    refine ⟨k, ?_⟩
    simp only [R, LinearMap.pow_mulRight, hk]
    ext1 Y; simp
  have hcomm : Commute L R := by
    ext1 Y; simp [L, R, Matrix.mul_assoc]
  let T : Module.End K (Matrix n n K) := l' • R + l • L + L * R
  have hc1 : Commute (l' • R) (l • L) := (hcomm.symm.smul_left l').smul_right l
  have hc3 : Commute (l' • R) (L * R) := (Commute.mul_right hcomm.symm (Commute.refl R)).smul_left l'
  have hc4 : Commute (l • L) (L * R) := (Commute.mul_right (Commute.refl L) hcomm).smul_left l
  have hTn : IsNilpotent T := by
    have h1 : IsNilpotent (l' • R + l • L) :=
      Commute.isNilpotent_add hc1 (hRn.smul l') (hLn.smul l)
    exact Commute.isNilpotent_add (hc3.add_left hc4) h1 (hcomm.isNilpotent_mul_left hRn)
  have hTY : ∀ Y, T Y = c * Y * a - (l' * l) • Y := by
    intro Y
    have hc' : c = Nc + l' • (1 : Matrix n n K) := by simp [hNc]
    have ha' : a = Na + l • (1 : Matrix n n K) := by simp [hNa]
    rw [hc', ha']
    simp only [T, L, R, LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply, mul_add, add_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, smul_smul, smul_add]
    abel_nf
    rw [mul_comm l l', Matrix.mul_assoc, neg_smul, one_smul]
    abel
  have hT1 : T X = (1 - l' * l) • X := by rw [hTY, h, sub_smul, one_smul]
  have hTX : ∀ k : ℕ, (T ^ k) X = (1 - l' * l) ^ k • X := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Module.End.mul_apply, hT1, map_smul, ih, smul_smul, pow_succ, mul_comm]
  obtain ⟨k, hk⟩ := hTn
  have := hTX k
  rw [hk] at this
  have hne : (1 - l' * l) ^ k ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 (Ne.symm hμ))
  simpa [hne, eq_comm] using this

end CFSG.LeanEval.Ore.SUn.Regular
