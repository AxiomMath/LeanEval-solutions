module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.ES.PZ.Region
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.ES.PZ.IdentBounds
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.ES.PZ.IdentUpper
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.ES.PZ.IdentB1
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.ES.PZ.IdentB2
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.ES.PZ.IdentTwelve

set_option maxSynthPendingDepth 3

/-!
# Pointwise identities for the Popa–Zagier coefficient functions

Everything here is a statement about functions of the four integer entries `(a, b, c, d)`;
each was checked numerically (all integer tuples in boxes of radius ≤ 6, no determinant
hypothesis; weights as in `Region.lean`).  Suggested proof technique: unfold, then case-split on
the sign (`<, =, >`) of the finitely many linear forms occurring, pruning contradictory branches
with `omega`; or follow the paper's decomposition (proof of Lemma 5(b) and Theorem 4(a)).
-/

@[expose] public section

namespace RamanujanPetersson

/-- **Lemma 5(b)** (eq. (12) = eq. (13)): `T̃ = -E + H + (X - SXS) + (Y - U²YU) + (Z - U²ZU)`
as functions on `±`-classes. -/
theorem pzFun_twelve (M : Mat2) :
    pzHat pzFun M = -pzHat pzE M + pzHat pzH M
      + (pzHat pzX M - pzHat pzX (matSinv * M * matSinv))
      + (pzHat pzY M - pzHat pzY (matUinv * matUinv * M * matUinv))
      + (pzHat pzZ M - pzHat pzZ (matUinv * matUinv * M * matUinv)) := by
  exact pzFun_twelve_main M

/-- (B), first half, pointwise: `ξ (1 + S)` is `U`-invariant (Theorem 4(a), first line of (14)). -/
theorem pzFun_B1 (N : Mat2) :
    pzHat pzFun (matUinv * N) + pzHat pzFun (matUinv * N * matSinv)
      = pzHat pzFun N + pzHat pzFun (N * matSinv) := by
  exact pzFun_B1_main N

/-- (B), second half, pointwise: `ξ (1 + U + U²)` is `S`-invariant (second line of (14)). -/
theorem pzFun_B2 (N : Mat2) :
    pzHat pzFun (matSinv * N) + pzHat pzFun (matSinv * N * matUinv)
        + pzHat pzFun (matSinv * N * (matUinv * matUinv))
      = pzHat pzFun N + pzHat pzFun (N * matUinv) + pzHat pzFun (N * (matUinv * matUinv)) := by
  exact pzFun_B2_main N

/-- (A) on the upper triangular `T`-orbits: for `M = [[a, b], [0, d]]` with `a, d > 0`,
`∑ₖ ( T̃̂(TᵏM) - T̃̂(S⁻¹TᵏM) ) = 1`.  (Only `T₁` contributes to the first sum, only `T₃, T₄`
to the second; cases `a < d`, `a = d`, `a > d`, and `b` relative to `d - a`; the sum over `k` has
at most two non-zero terms.) -/
theorem pzHat_upper_sum (a d b : ℤ) (ha : 0 < a) (hd : 0 < d) :
    ∑ᶠ k : ℤ, (pzHat pzFun !![a, b + k * d; 0, d]
        - pzHat pzFun (matSinv * !![a, b + k * d; 0, d])) = 1 := by
  exact pzHat_upper_sum' a d b ha hd

/-- The regions force the normalisation `c > 0` or `c = 0 < a`. -/
theorem pzFun_normalized {M : Mat2} (h : pzFun M ≠ 0) : 0 < M 1 0 ∨ (M 1 0 = 0 ∧ 0 < M 0 0) := by
  exact pzFun_normalized' h

/-- Lemma 5(a): finiteness. At fixed determinant `n ≥ 1` each of the functions below has
all entries bounded by `n` on its support (checked numerically for `n ≤ 8`). -/
theorem pzFun_bound {n : ℕ} (hn : 1 ≤ n) {M : Mat2} (hM : M.det = n) (h : pzFun M ≠ 0)
    (i j : Fin 2) : |M i j| ≤ n := by
  exact pzFun_bound' hn hM h i j

theorem pzE_bound {n : ℕ} (hn : 1 ≤ n) {M : Mat2} (hM : M.det = n) (h : pzE M ≠ 0)
    (i j : Fin 2) : |M i j| ≤ n := by
  exact pzE_bound' hn hM h i j

theorem pzH_bound {n : ℕ} (hn : 1 ≤ n) {M : Mat2} (hM : M.det = n) (h : pzH M ≠ 0)
    (i j : Fin 2) : |M i j| ≤ n := by
  exact pzH_bound' hn hM h i j

theorem pzX_bound {n : ℕ} (hn : 1 ≤ n) {M : Mat2} (hM : M.det = n) (h : pzX M ≠ 0)
    (i j : Fin 2) : |M i j| ≤ n := by
  exact pzX_bound' hn hM h i j

theorem pzY_bound {n : ℕ} (hn : 1 ≤ n) {M : Mat2} (hM : M.det = n) (h : pzY M ≠ 0)
    (i j : Fin 2) : |M i j| ≤ n := by
  exact pzY_bound' hn hM h i j

theorem pzZ_bound {n : ℕ} (hn : 1 ≤ n) {M : Mat2} (hM : M.det = n) (h : pzZ M ≠ 0)
    (i j : Fin 2) : |M i j| ≤ n := by
  exact pzZ_bound' hn hM h i j

/-- `E` is supported on elliptic matrices with `c > 0` (no determinant hypothesis needed:
`(a-d)² ≤ c(-b)` gives `tr² - 4 det = (a-d)² + 4bc < 0`). -/
theorem pzE_ne_zero {M : Mat2} (h : pzE M ≠ 0) : M.trace ^ 2 < 4 * M.det ∧ 0 < M 1 0 := by
  exact pzE_ne_zero' h

/-- `H` is supported on `[[a, b], [0, d]]` with `a > 0` and `0 ≤ b ≤ d - a`. -/
theorem pzH_ne_zero {M : Mat2} (h : pzH M ≠ 0) :
    M 1 0 = 0 ∧ 0 < M 0 0 ∧ 0 ≤ M 0 1 ∧ M 0 1 ≤ M 1 1 - M 0 0 := by
  exact pzH_ne_zero' h

/-- value of `H` at a positive scalar matrix. -/
theorem pzH_scalar (a : ℤ) (ha : 0 < a) : pzH !![a, 0; 0, a] = 1 / 6 := by
  exact pzH_scalar' a ha

end RamanujanPetersson
