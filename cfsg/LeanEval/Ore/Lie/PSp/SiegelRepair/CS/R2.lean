module

public import LeanEval.Ore.Lie.PSp.SiegelRepair.Defs
public import LeanEval.Ore.Lie.PSp.SiegelRepair.Move
public import LeanEval.Ore.Lie.PSp.SiegelRepair.CS.CoreMain

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix PSpTorus

variable {n : ℕ} {K : Type} [Field K]

/-- **R2** (rank-2 up-move).  For a symmetric `C` of rank `≥ 2` there is a symmetric `B₀` with
`det(1 + B₀C) = 1` and `1 + B₀C` servable.

Recipe (numerics: `numerics/psp-repair/NOTES.md`).  Pick `i ≠ j` with rows `C_i, C_j` independent (if all pairs were
dependent, `C = vecMulVec`).  Put `B₀ = α E_ii + β E_jj + γ (E_ij + E_ji)`, `S = [[α,γ],[γ,β]]`, `G = [[C_ii,C_ij],[C_ij,C_jj]]`.
Then `det(1+B₀C) = det(I₂ + S G)` (`Matrix.det_one_add_mul_comm`), `rank(B₀C) = 2` iff `S` invertible, and
`ker(B₀C + μ) ≅ ker(SG + μ)` for `μ ≠ 0`.  So the conditions reduce to: `S` invertible symmetric, `det(I+SG) = 1`
(`⇔ tr(SG) + det S det G = 0`), and `SG ≠ I` (only needed if `Nat.card K = 3`).
* `G = 0`: `S = [[0,1],[1,0]]`.
* `Δ = det G ≠ 0`, `τ = tr G ≠ 0`: `S = -(τ/Δ) I`.
* `Δ ≠ 0`, `τ = 0`, `char ≠ 2`: `S = (2/Δ) G`.
* `char = 2`, `G = [[0,b],[b,0]]` (**alternating**): NO 2×2 solution (`det(I+SG) = 1 + b² det S`).  Needs another pair `(i,j)`
  if `C` has rank `≥ 4`, or a rank-3 `B₀` using a vector of `ker C` if `rank C = 2` (e.g. `q=2`, `C = E₁₂+E₂₁`:
  `B₀ = [[1,1,1],[1,1,0],[1,0,0]]`).
* `Nat.card K ∈ {2,3}`: finite check (`/tmp/t22.py`: all `G` work except `q=2`, `G = [[0,1],[1,0]]`).
-/
theorem R2 (hn : 3 ≤ n) [Finite K] (C : Matrix (Fin n) (Fin n) K) (hCs : Cᵀ = C)
    (hr : ¬ ∃ u v : Fin n → K, vecMulVec u v = C) :
    ∃ B₀ : Matrix (Fin n) (Fin n) K, B₀ᵀ = B₀ ∧ (1 + B₀ * C).det = 1 ∧ SiegelServable n K (1 + B₀ * C) := by
  exact core_one hn hCs hr

end CFSG.LeanEval.Ore
