module

public import LeanEval.Ore.Lie.PSU.RankGauss.Defs
public import LeanEval.Ore.Lie.PSU.RankGauss.Orthonormal
public import LeanEval.Ore.Lie.PSU.RankGauss.StepOne
public import LeanEval.Ore.Lie.PSU.RankGauss.ScalarComm
public import LeanEval.Ore.Lie.PSU.RankGauss.Su2Main

/-!
# Sorried sub-lemmas for the large-`q` case of `PSU_n(q)`, `n ≥ 4` (to be dispatched)

Setting for every statement: `K` a finite field, `σ : K →+* K` the `q`-Frobenius
(`σ x = x ^ q`, `σ (σ x) = x`), `Nat.card K = q ^ 2`, `Jn n` the antidiagonal Hermitian form,
`Un σ n` / `SUn σ n` the (special) unitary groups as subgroups of `GL (Fin n) K`.
-/

public section

namespace CFSG.LeanEval.Ore.SUn

open Matrix

variable {K : Type} [Field K] [Finite K] {q : ℕ} (σ : K →+* K)
  (hσ : ∀ x, σ x = x ^ q) (hσσ : ∀ x, σ (σ x) = x) (hK : Nat.card K = q ^ 2)

include hσ hσσ hK in
/-- **S1.** The antidiagonal Hermitian form `J_n` has an orthonormal basis:
there is `P ∈ GL_n(K)` with `P^* J_n P = 1`.  (Induct `n → n + 2`: block diagonal sum of the
`(n)`-case with the `2 × 2` hyperbolic plane `[[0,1],[1,0]]`, whose orthonormal basis is
`(1, β), (γ, -σ β γ)` with `β + σ β = 1`, `γ σ γ = -1`; base cases `n = 0, 1`.
Uses `trace_surj`, `norm_surj` from `Lie/PSU/Three/Field.lean`.) -/
theorem exists_orthonormal (hq : 3 ≤ q) (n : ℕ) :
    ∃ P : GL (Fin n) K,
      adjN σ (P : Matrix (Fin n) (Fin n) K) * Jn n * (P : Matrix (Fin n) (Fin n) K) = 1 :=
  exists_orthonormal_aux σ hσ hσσ hK hq n

/- **S2** (`step_one`) is proved in `RankGauss/StepOne.lean`. -/

include hσ hσσ hK in
/-- **S5 (scalar commutator).** A scalar `μ • 1_k` with `μ σ μ = 1`, `μ ^ k = 1`, is a commutator
of two unitary matrices (cyclic shift `a` and `b = diag(β μ^i)` in an orthonormal basis, S1;
if `μ` has order `d < k` use `k / d` orbits with distinct base points). -/
theorem scalar_comm {k : ℕ} (hq : k + 3 ≤ q) (hk : 2 ≤ k) (μ : K) (h1 : μ * σ μ = 1) (hμ : μ ^ k = 1) :
    ∃ a ∈ Un σ k, ∃ b ∈ Un σ k,
      ((a * b * a⁻¹ * b⁻¹ : GL (Fin k) K) : Matrix (Fin k) (Fin k) K) =
        μ • (1 : Matrix (Fin k) (Fin k) K) := by
  obtain ⟨P, hP⟩ := exists_orthonormal σ hσ hσσ hK (by omega) k
  exact scalar_comm_of_basis P hP (by omega) μ h1 hμ

include hσ hσσ hK in
/-- **S6 (`T(2)`).** Every non-scalar element of `SU_2(J_2)` is a commutator of unitary matrices
(`SU_2 ≅ SL_2(F_q)`; reduce to `g₂₂ = 1`, i.e. `g ∈ U·U⁻`, then Ellers–Gordeev with a regular
torus element as in `Lie/PSU/Three/*`). -/
theorem su2_comm (hq : 5 ≤ q) {g : GL (Fin 2) K} (hg : g ∈ SUn σ 2) (hns : ¬ IsScalar g) :
    ∃ a ∈ Un σ 2, ∃ b ∈ Un σ 2,
      ((a * b * a⁻¹ * b⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) = g := by
  obtain ⟨a, ha, b, hb, h⟩ := su2_main hσ hσσ hK (by omega) hg hns
  exact ⟨a, ha, b, hb, by rw [h]⟩

end CFSG.LeanEval.Ore.SUn
