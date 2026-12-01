module

public import LeanEval.Ore.Lie.GLCore.Bridge
public import LeanEval.Ore.Lie.PSU.Small2.Defs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly

/-!
# The inverse of a cyclic matrix is cyclic with the reciprocal polynomial (S2 / P2 helper)

`IsCyc B f` and `f.coeff 0 ≠ 0` give `IsCyc B⁻¹ (frev f)`.
-/

public section

namespace CFSG.LeanEval.Ore.GLNielsen

open Matrix Polynomial CFSG.LeanEval.Ore.GLCore CFSG.LeanEval.Ore.SUn.Small2

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem aeval_reverse_eq' (s T : Matrix ι ι K) (hsT : s * T = 1) (hTs : T * s = 1)
    (f : K[X]) : aeval s f.reverse = s ^ f.natDegree * aeval T f := by
  set N := f.natDegree with hN
  have hrN : f.reverse.natDegree ≤ N := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [Polynomial.coeff_reverse, Polynomial.revAt_eq_self_of_lt (by omega)]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hcomm : Commute s T := by unfold Commute SemiconjBy; rw [hsT, hTs]
  have hpow : ∀ i : ℕ, i ≤ N → s ^ N * T ^ i = s ^ (N - i) := by
    intro i hi
    have hsi : s ^ i * T ^ i = 1 := by rw [← hcomm.mul_pow, hsT, one_pow]
    calc s ^ N * T ^ i = s ^ (N - i) * (s ^ i * T ^ i) := by
          rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hi]
      _ = s ^ (N - i) := by rw [hsi, mul_one]
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hrN), aeval_eq_sum_range' (Nat.lt_succ_of_le (le_refl N)),
    Finset.mul_sum]
  have h1 : ∀ i ∈ Finset.range (N + 1), s ^ N * (f.coeff i • T ^ i) = f.coeff i • s ^ (N - i) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [Matrix.mul_smul, hpow i (by omega)]
  rw [Finset.sum_congr rfl h1]
  have h2 := Finset.sum_range_reflect (fun i => f.coeff i • s ^ (N - i)) (N + 1)
  rw [← h2]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  have hi' : i ≤ N := by omega
  have : N + 1 - 1 - i = N - i := by omega
  rw [this, Polynomial.coeff_reverse, Polynomial.revAt_le hi']
  have : N - (N - i) = i := by omega
  rw [this]

theorem natTrailingDegree_zero_of {p : K[X]} (h : p.coeff 0 ≠ 0) : p.natTrailingDegree = 0 :=
  Polynomial.natTrailingDegree_eq_zero_of_constantCoeff_ne_zero h

theorem reverse_reverse_of {p : K[X]} (h : p.coeff 0 ≠ 0) : p.reverse.reverse = p := by
  have h1 : p.reverse.natDegree = p.natDegree := by
    rw [Polynomial.reverse_natDegree, natTrailingDegree_zero_of h]; rfl
  unfold Polynomial.reverse
  have h1' : (Polynomial.reflect p.natDegree p).natDegree = p.natDegree := h1
  rw [h1']
  exact Polynomial.reflect_reflect

theorem isCyc_inv_frev {B : Matrix ι ι K} {f : K[X]} (hB : IsCyc B f) (h0 : f.coeff 0 ≠ 0) :
    IsCyc B⁻¹ (frev f) := by
  have hcp := hB.1
  have hdet : IsUnit B.det := by
    rw [Matrix.det_eq_sign_charpoly_coeff, hcp]
    exact (IsUnit.mk0 _ (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) h0))
  have h1 : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  have h2 : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul _ hdet
  have hn : f.natDegree = Fintype.card ι := hB.natDegree_eq
  set m' := minpoly K B⁻¹ with hm'
  have hmon : m'.Monic := minpoly.monic (Matrix.isIntegral _)
  have hm0 : m' ≠ 0 := hmon.ne_zero
  have hdc : m' ∣ B⁻¹.charpoly := Matrix.minpoly_dvd_charpoly _
  have hcmon := Matrix.charpoly_monic B⁻¹
  have hcdeg : B⁻¹.charpoly.natDegree = Fintype.card ι := Matrix.charpoly_natDegree_eq_dim _
  have hmle : m'.natDegree ≤ Fintype.card ι := by
    rw [← hcdeg]; exact Polynomial.natDegree_le_of_dvd hdc hcmon.ne_zero
  have hker : aeval B m'.reverse = 0 := by
    rw [aeval_reverse_eq' B B⁻¹ h1 h2, minpoly.aeval, mul_zero]
  have hfd : f ∣ m'.reverse := hB.dvd hker
  have hrne : m'.reverse ≠ 0 := by
    intro h; apply hm0; simpa using (Polynomial.reverse_eq_zero.1 h)
  have hrle : m'.reverse.natDegree ≤ m'.natDegree := by
    rw [Polynomial.reverse_natDegree]; omega
  have hrge : f.natDegree ≤ m'.reverse.natDegree := Polynomial.natDegree_le_of_dvd hfd hrne
  have hdeg : m'.natDegree = Fintype.card ι := by omega
  have hrdeg : m'.reverse.natDegree = Fintype.card ι := by omega
  have htr : m'.natTrailingDegree = 0 := by
    have := Polynomial.reverse_natDegree m'
    have := Polynomial.natTrailingDegree_le_natDegree (p := m')
    omega
  have hmc : m' = B⁻¹.charpoly := by
    have := Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmon hcmon hdc (by omega)
    exact this.symm ▸ rfl
  have hm00 : m'.coeff 0 ≠ 0 := by
    have := (Polynomial.trailingCoeff_nonzero_iff_nonzero (p := m')).2 hm0
    rwa [Polynomial.trailingCoeff, htr] at this
  obtain ⟨s, hs⟩ := hfd
  have hf0 : f ≠ 0 := hB.monic.ne_zero
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs; exact hrne (by simp [hs])
  have hsd : s.natDegree = 0 := by
    have := Polynomial.natDegree_mul hf0 hs0
    rw [← hs] at this; omega
  rw [Polynomial.eq_C_of_natDegree_eq_zero hsd] at hs
  have hmm : m' = C (s.coeff 0) * f.reverse := by
    have := congrArg Polynomial.reverse hs
    rw [reverse_reverse_of hm00, Polynomial.reverse_mul_of_domain] at this
    simpa [mul_comm] using this
  have hc : s.coeff 0 = (f.coeff 0)⁻¹ := by
    have := hmon.leadingCoeff
    rw [hmm, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, Polynomial.reverse_leadingCoeff] at this
    rw [Polynomial.trailingCoeff, natTrailingDegree_zero_of h0] at this
    exact eq_inv_of_mul_eq_one_left this
  have hfr : m' = frev f := by rw [hmm, hc]; rfl
  exact ⟨hmc ▸ hfr, hfr⟩

end CFSG.LeanEval.Ore.GLNielsen
