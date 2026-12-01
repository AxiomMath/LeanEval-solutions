module

public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# F56, linear algebra: traces of a basis of  with prescribed structure constants

Blueprint node D1.c (Example 4.12), linear-algebra helper for the splitting argument. Paper: Bridson–McReynolds–Reid–Spitler, *Absolute profinite rigidity and
hyperbolic geometry*, Ann. of Math. 192 (2020).

Main results: `thetaK`, `cK`, `trace_eq_phi_theta`, `trace_comb`, `trace_comb_sq`, `sq_eq_zero_of_trace`.
-/

@[expose] public section

set_option autoImplicit false

namespace AbsoluteProfiniteRigidity.Submission.D1

open Module Matrix

/-- Coordinates of a `2×2` matrix in the standard basis are its entries. -/
theorem stdBasis_repr_fin {E : Type*} [Field E] (M : Matrix (Fin 2) (Fin 2) E) (i j : Fin 2) :
    (Matrix.stdBasis E (Fin 2) (Fin 2)).repr M (i, j) = M i j := by
  simp [Matrix.stdBasis]

/-- The trace of left multiplication by `A` on `M₂(E)` is `2 tr A`. -/
theorem trace_mulLeft_two {E : Type*} [Field E] (A : Matrix (Fin 2) (Fin 2) E) :
    LinearMap.trace E (Matrix (Fin 2) (Fin 2) E) (LinearMap.mulLeft E A) = 2 * A.trace := by
  rw [LinearMap.trace_eq_matrix_trace E (Matrix.stdBasis E (Fin 2) (Fin 2))]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.mulLeft_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.stdBasis_eq_single, Matrix.trace_fin_two,
    stdBasis_repr_fin]
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply]
  ring

/-- For a basis `Z` of `M₂(E)` with structure constants `s`, `2 tr Zₖ = φ (Σⱼ s_kjj)`. -/
theorem two_mul_trace_eq {K E : Type*} [Field K] [Field E] (φ : K →+* E)
    (s : Fin 4 → Fin 4 → Fin 4 → K) (Z : Fin 4 → Matrix (Fin 2) (Fin 2) E)
    (hZ : LinearIndependent E Z)
    (hrel : ∀ i j, Z i * Z j = ∑ k, φ (s i j k) • Z k) (k : Fin 4) :
    2 * (Z k).trace = φ (∑ j, s k j j) := by
  have hcard : Fintype.card (Fin 4) = finrank E (Matrix (Fin 2) (Fin 2) E) := by
    simp [Module.finrank_matrix]
  let b := basisOfLinearIndependentOfCardEqFinrank hZ hcard
  have hb : ∀ i, b i = Z i := fun i => by simp [b]
  rw [← trace_mulLeft_two, LinearMap.trace_eq_matrix_trace E b]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.mulLeft_apply,
    hb, hrel]
  have : ∀ j, b.repr (∑ l, φ (s k j l) • Z l) j = φ (s k j j) := fun j => by
    simp only [← hb, map_sum, map_smul, Module.Basis.repr_self]
    simp [Finsupp.single_apply]
  rw [map_sum]
  exact Finset.sum_congr rfl (fun j _ => this j)


/-- Reduced trace on the generators: `θ_k = (Σ_j s_kjj) / 2`. -/
noncomputable def thetaK {K : Type*} [Field K] (s : Fin 4 → Fin 4 → Fin 4 → K) (k : Fin 4) : K :=
  (∑ j, s k j j) / 2

/-- The quadratic form `tr (m²)` in the coordinates of `m = Σ tᵢ Zᵢ`. -/
noncomputable def cK {K : Type*} [Field K] (s : Fin 4 → Fin 4 → Fin 4 → K) (i j : Fin 4) : K :=
  ∑ k, s i j k * thetaK s k

/-- Over characteristic `≠ 2`, `tr Zₖ = φ (θₖ)` for the reduced-trace coordinates `θ = thetaK s`. -/
theorem trace_eq_phi_theta {K E : Type*} [Field K] [Field E] (φ : K →+* E)
    (s : Fin 4 → Fin 4 → Fin 4 → K) (Z : Fin 4 → Matrix (Fin 2) (Fin 2) E)
    (hZ : LinearIndependent E Z)
    (hrel : ∀ i j, Z i * Z j = ∑ k, φ (s i j k) • Z k) (h2 : (2 : E) ≠ 0) (k : Fin 4) :
    (Z k).trace = φ (thetaK s k) := by
  have := two_mul_trace_eq φ s Z hZ hrel k
  rw [thetaK, map_div₀, map_ofNat]
  field_simp
  linear_combination this

/-- Trace of a linear combination `Σ tᵢ Zᵢ` of the basis elements. -/
theorem trace_comb {K E : Type*} [Field K] [Field E] (φ : K →+* E)
    (s : Fin 4 → Fin 4 → Fin 4 → K) (Z : Fin 4 → Matrix (Fin 2) (Fin 2) E)
    (htr : ∀ k, (Z k).trace = φ (thetaK s k)) (t : Fin 4 → E) :
    (∑ i, t i • Z i).trace = ∑ i, t i * φ (thetaK s i) := by
  simp [Matrix.trace_sum, htr]

/-- Trace of the square of a linear combination `Σ tᵢ Zᵢ`, as the quadratic form with coefficients
  `cK s`. -/
theorem trace_comb_sq {K E : Type*} [Field K] [Field E] (φ : K →+* E)
    (s : Fin 4 → Fin 4 → Fin 4 → K) (Z : Fin 4 → Matrix (Fin 2) (Fin 2) E)
    (hrel : ∀ i j, Z i * Z j = ∑ k, φ (s i j k) • Z k)
    (htr : ∀ k, (Z k).trace = φ (thetaK s k)) (t : Fin 4 → E) :
    ((∑ i, t i • Z i) * (∑ i, t i • Z i)).trace = ∑ i, ∑ j, t i * t j * φ (cK s i j) := by
  have : (∑ i, t i • Z i) * (∑ i, t i • Z i) = ∑ i, ∑ j, (t i * t j) • (Z i * Z j) := by
    rw [Finset.sum_mul_sum]
    simp only [smul_mul_smul_comm]
  rw [this]
  simp only [Matrix.trace_sum, Matrix.trace_smul, hrel, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [cK, map_sum, map_mul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, htr,
    Finset.mul_sum]

/-- A trace-zero `2×2` matrix with trace-zero square squares to zero (characteristic `≠ 2`). -/
theorem sq_eq_zero_of_trace {E : Type*} [Field E] (h2 : (2 : E) ≠ 0) (m : Matrix (Fin 2) (Fin 2) E)
    (h1 : m.trace = 0) (h3 : (m * m).trace = 0) : m * m = 0 := by
  rw [Matrix.trace_fin_two] at h1 h3
  have hd : m 1 1 = - m 0 0 := by linear_combination h1
  have hz : m 0 0 * m 0 0 + m 0 1 * m 1 0 = 0 := by
    have : 2 * (m 0 0 * m 0 0 + m 0 1 * m 1 0) = 0 := by
      simp only [Matrix.mul_apply, Fin.sum_univ_two] at h3
      rw [hd] at h3
      linear_combination h3
    exact (mul_eq_zero.1 this).resolve_left h2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hd] <;>
    first | (linear_combination hz) | (linear_combination (-1 : E) * hz) | ring

end AbsoluteProfiniteRigidity.Submission.D1
