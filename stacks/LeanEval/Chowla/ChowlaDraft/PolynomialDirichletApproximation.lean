module

public import Mathlib

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-! Polynomial Dirichlet approximation and reciprocal-congruence factorization.
The denominator need not be a unit modulo the modulus. -/

namespace ChowlaAndTwinPrimeOverFqT

open Polynomial
open scoped BigOperators Classical

noncomputable section

variable {F : Type*} [Field F]

/-- The L highest remainder coefficients of multiplication by a fixed polynomial. -/
def dirichletRemainderCoefficients (M a : F[X]) (L : ℕ) :
    degreeLT F (L+1) →ₗ[F] (Fin L → F) where
  toFun v i := ((a * v.val) %ₘ M).coeff (M.natDegree-L+i.val)
  map_add' v w := by
    funext i
    simp [mul_add, add_modByMonic]
  map_smul' c v := by
    funext i
    simp [smul_modByMonic]

/-- More denominator coefficients than constraints give a nonzero kernel vector. -/
theorem dirichletRemainderCoefficients_ker_ne_bot (M a : F[X]) (L : ℕ) :
    (dirichletRemainderCoefficients M a L).ker ≠ ⊥ := by
  let : Module.Finite F (degreeLT F (L+1)) := Module.Finite.of_basis (degreeLT.basis F (L+1))
  apply LinearMap.ker_ne_bot_of_finrank_lt
  rw [(degreeLTEquiv F (L+1)).finrank_eq, Module.finrank_pi, Module.finrank_pi]
  simp

/-- Polynomial Dirichlet approximation over any field, including L=0 and L=deg M. -/
theorem exists_polynomial_dirichlet_approximation {M : F[X]} (hM : M.Monic)
    (a : F[X]) {L : ℕ} (hL : L ≤ M.natDegree) :
    ∃ v : F[X], v ≠ 0 ∧ v.natDegree ≤ L ∧
      ((a*v) %ₘ M).degree < (M.natDegree-L : ℕ) ∧ M ∣ a*v - (a*v) %ₘ M := by
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (dirichletRemainderCoefficients_ker_ne_bot M a L)
  have hv0' : (v : F[X]) ≠ 0 := fun h => hv0 (Subtype.ext h)
  have hvdeg : (v : F[X]).natDegree ≤ L := by
    have h := (natDegree_lt_iff_degree_lt hv0').mpr (mem_degreeLT.mp v.property)
    omega
  refine ⟨v.val, hv0', hvdeg, ?_, ?_⟩
  · apply (degree_lt_iff_coeff_zero _ _).mpr
    intro j hj
    by_cases hjr : j < M.natDegree
    · let i : Fin L := ⟨j-(M.natDegree-L), by omega⟩
      have hc := congrFun (LinearMap.mem_ker.mp hv) i
      change ((a * v.val) %ₘ M).coeff (M.natDegree-L+i.val) = 0 at hc
      simpa only [i, Nat.add_sub_of_le hj] using hc
    · have hrem : ((a * v.val) %ₘ M).degree < (M.natDegree : ℕ) := by
        simpa only [degree_eq_natDegree hM.ne_zero] using degree_modByMonic_lt (a*v.val) hM
      exact (degree_lt_iff_coeff_zero _ _).mp hrem j (Nat.le_of_not_gt hjr)
  · exact dvd_sub_comm.mp (dvd_modByMonic_sub (a*v.val) M)

/-- The ordinary Euclidean remainder version of the approximation. -/
theorem exists_polynomial_dirichlet_approximation_mod {M : F[X]} (hM : M.Monic)
    (a : F[X]) {L : ℕ} (hL : L ≤ M.natDegree) :
    ∃ v : F[X], v ≠ 0 ∧ v.natDegree ≤ L ∧
      ((a*v) % M).degree < (M.natDegree-L : ℕ) ∧ M ∣ a*v - (a*v) % M := by
  simpa only [modByMonic_eq_mod _ hM] using
    exists_polynomial_dirichlet_approximation hM a hL

/-- A nonzero denominator of degree below the modulus is not divisible by it. -/
theorem polynomial_denominator_not_dvd {M v : F[X]} (hv : v ≠ 0)
    (hdeg : v.natDegree < M.natDegree) : ¬ M ∣ v :=
  fun h => (not_lt_of_ge (natDegree_le_of_dvd h hv)) hdeg

/-- A coprime reciprocal coefficient forces the approximation numerator to be nonzero. -/
theorem polynomial_approximation_numerator_ne_zero {M a u v : F[X]}
    (ha : IsCoprime a M) (hv : ¬ M ∣ v) (h : M ∣ a*v-u) : u ≠ 0 := by
  intro hu
  rw [hu, sub_zero] at h
  exact hv (ha.symm.dvd_of_dvd_mul_left h)

/-- The useful strict range gives a genuine denominator and, for unit coefficients,
a nonzero numerator. No unit hypothesis is made about the denominator. -/
theorem exists_polynomial_dirichlet_approximation_strict {M : F[X]} (hM : M.Monic)
    (a : F[X]) {L : ℕ} (hL : L < M.natDegree) :
    ∃ u v : F[X], v ≠ 0 ∧ v.natDegree ≤ L ∧ u = (a*v) % M ∧
      u.degree < (M.natDegree-L : ℕ) ∧ M ∣ a*v-u ∧ ¬ M ∣ v ∧
      (IsCoprime a M → u ≠ 0) := by
  obtain ⟨v, hv, hvL, hu, hcong⟩ := exists_polynomial_dirichlet_approximation_mod hM a hL.le
  have hMv := polynomial_denominator_not_dvd hv (hvL.trans_lt hL)
  exact ⟨(a*v)%M, v, hv, hvL, rfl, hu, hcong, hMv,
    fun ha => polynomial_approximation_numerator_ne_zero ha hMv hcong⟩

/-- The polynomial identity underlying reciprocal factorization. -/
theorem reciprocal_factorization_of_identity {M u v x y z : F[X]}
    (hz : u*x*y-v*(x+y) = z*M) : (u*x-v)*(u*y-v) = v^2+u*z*M := by
  calc
    (u*x-v)*(u*y-v) = v^2+u*(u*x*y-v*(x+y)) := by ring
    _ = v^2+u*z*M := by rw [hz]; ring

/-- Two reciprocal congruences give an exact polynomial identity and factorization.
This algebra does not require the residue classes of x or y to be units. -/
theorem reciprocal_congruence_factorization {M a u v x y : F[X]}
    (hxy : M ∣ a*x*y-x-y) (hav : M ∣ a*v-u) :
    ∃ z : F[X], u*x*y-v*(x+y) = z*M ∧
      (u*x-v)*(u*y-v) = v^2+u*z*M := by
  have hd : M ∣ u*x*y-v*(x+y) := by
    have h := dvd_sub (dvd_mul_of_dvd_right hxy v) (dvd_mul_of_dvd_left hav (x*y))
    convert h using 1; ring
  obtain ⟨z, hz⟩ := hd
  have hz' : u*x*y-v*(x+y) = z*M := hz.trans (mul_comm M z)
  exact ⟨z, hz', reciprocal_factorization_of_identity hz'⟩

/-- The factored polynomial cannot vanish for a squarefree modulus and a denominator
not divisible by that modulus. -/
theorem reciprocal_factor_rhs_ne_zero {M u v z : F[X]} (hM : Squarefree M)
    (hv : ¬ M ∣ v) : v^2+u*z*M ≠ 0 := by
  intro hz
  have hdiv : M ∣ v^2 := by
    rw [eq_neg_of_add_eq_zero_left hz]
    exact dvd_neg.mpr (dvd_mul_left M (u*z))
  exact hv ((hM.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp hdiv)

/-- The low-degree denominator form of nonvanishing. -/
theorem reciprocal_factor_rhs_ne_zero_of_degree {M u v z : F[X]} (hM : Squarefree M)
    (hv : v ≠ 0) (hdeg : v.natDegree < M.natDegree) : v^2+u*z*M ≠ 0 :=
  reciprocal_factor_rhs_ne_zero hM (polynomial_denominator_not_dvd hv hdeg)

/-- Dividing an exact polynomial identity by a nonzero modulus subtracts its degree.
The estimate also covers the zero witness. -/
theorem polynomial_witness_natDegree_le {M N z : F[X]} (hM : M ≠ 0)
    (hz : N = z*M) {H : ℕ} (hN : N.natDegree ≤ H) : z.natDegree ≤ H-M.natDegree := by
  by_cases hz0 : z = 0
  · simp [hz0]
  · rw [hz, natDegree_mul hz0 hM] at hN
    omega

/-- Sharp safe degree budget for the reciprocal-factorization witness. -/
theorem reciprocal_witness_natDegree_le {M u v x y z : F[X]} (hM : M ≠ 0)
    (hz : u*x*y-v*(x+y) = z*M) :
    z.natDegree ≤ max (u.natDegree+x.natDegree+y.natDegree)
      (v.natDegree+max x.natDegree y.natDegree) - M.natDegree := by
  apply polynomial_witness_natDegree_le hM hz
  apply (natDegree_sub_le _ _).trans
  apply max_le_max
  · exact natDegree_mul_le.trans (Nat.add_le_add_right natDegree_mul_le _)
  · exact natDegree_mul_le.trans (Nat.add_le_add_left (natDegree_add_le x y) _)

/-- Direct degree bound for the nonzero polynomial whose divisors are counted. -/
theorem reciprocal_factor_rhs_natDegree_le (M u v z : F[X]) :
    (v^2+u*z*M).natDegree ≤ max (2*v.natDegree)
      (u.natDegree+z.natDegree+M.natDegree) := by
  apply (natDegree_add_le _ _).trans
  apply max_le_max
  · exact (natDegree_pow v 2).le
  · exact natDegree_mul_le.trans (Nat.add_le_add_right natDegree_mul_le _)

/-- The factorization gives a second degree budget in terms of x and y alone. -/
theorem reciprocal_factor_rhs_natDegree_le_factors {M u v x y z : F[X]}
    (hz : u*x*y-v*(x+y) = z*M) :
    (v^2+u*z*M).natDegree ≤ max (u.natDegree+x.natDegree) v.natDegree +
      max (u.natDegree+y.natDegree) v.natDegree := by
  rw [← reciprocal_factorization_of_identity hz]
  apply natDegree_mul_le.trans
  apply Nat.add_le_add
  · exact (natDegree_sub_le _ _).trans (max_le_max natDegree_mul_le le_rfl)
  · exact (natDegree_sub_le _ _).trans (max_le_max natDegree_mul_le le_rfl)

/-- Uniform integer degree budgets for bounded numerator, denominator, and inputs. -/
theorem reciprocal_factorization_degree_budget {M u v x y z : F[X]}
    (hM : M ≠ 0) (hz : u*x*y-v*(x+y) = z*M) {U V T : ℕ}
    (hu : u.natDegree ≤ U) (hv : v.natDegree ≤ V)
    (hx : x.natDegree ≤ T) (hy : y.natDegree ≤ T) :
    z.natDegree ≤ max (U+2*T) (V+T)-M.natDegree ∧
      (v^2+u*z*M).natDegree ≤ 2*max (U+T) V := by
  constructor
  · apply (reciprocal_witness_natDegree_le hM hz).trans
    apply Nat.sub_le_sub_right
    omega
  · have h := reciprocal_factor_rhs_natDegree_le_factors hz
    omega

/-- Degree budgets specialized to a Dirichlet numerator and an input ball.
Natural subtraction keeps the zero-numerator and empty-ball boundaries valid. -/
theorem reciprocal_approximation_degree_budget {M u v x y z : F[X]}
    (hM : M ≠ 0) (hz : u*x*y-v*(x+y) = z*M) {L t : ℕ}
    (hu : u.degree < (M.natDegree-L : ℕ)) (hv : v.natDegree ≤ L)
    (hx : x.degree < (t : ℕ)) (hy : y.degree < (t : ℕ)) :
    z.natDegree ≤ max (M.natDegree-L-1+2*(t-1)) (L+(t-1))-M.natDegree ∧
      (v^2+u*z*M).natDegree ≤ 2*max (M.natDegree-L-1+(t-1)) L := by
  have hnat (f : F[X]) (n : ℕ) (hf : f.degree < (n : ℕ)) : f.natDegree ≤ n-1 := by
    by_cases hf0 : f = 0
    · simp [hf0]
    · have h := (natDegree_lt_iff_degree_lt hf0).mpr hf
      omega
  exact reciprocal_factorization_degree_budget hM hz
    (hnat u _ hu) hv (hnat x t hx) (hnat y t hy)

/-- With numerator zero, the witness has a sharper degree budget. -/
theorem reciprocal_zero_numerator_witness_natDegree_le {M v x y z : F[X]}
    (hM : M ≠ 0) (hz : -v*(x+y) = z*M) :
    z.natDegree ≤ v.natDegree+max x.natDegree y.natDegree-M.natDegree := by
  apply polynomial_witness_natDegree_le hM hz
  apply natDegree_mul_le.trans
  rw [natDegree_neg]
  exact Nat.add_le_add_left (natDegree_add_le x y) _

/-- The zero-numerator case produces exactly the nonzero square of the denominator. -/
theorem reciprocal_zero_numerator_rhs (M v z : F[X]) (hv : v ≠ 0) :
    v^2+(0 : F[X])*z*M = v^2 ∧ v^2 ≠ 0 ∧ (v^2).natDegree = 2*v.natDegree := by
  exact ⟨by simp, pow_ne_zero _ hv, natDegree_pow v 2⟩

end
end ChowlaAndTwinPrimeOverFqT
