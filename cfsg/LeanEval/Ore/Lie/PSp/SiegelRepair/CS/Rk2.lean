module

public import LeanEval.Ore.Lie.PSp.SiegelRepair.Defs
public import LeanEval.Ore.Lie.PSp.SiegelRepair.Move
public import LeanEval.Ore.Lie.PSp.SiegelRepair.CS.R2

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix PSpTorus

variable {n : ℕ} {K : Type} [Field K]

/-- `A = 1`, `rank C ≥ 2`: single `up(B₀)` move, `A' = 1 + B₀C`.  Pick `u,v` with `Cu,Cv` independent, `B₀ = [u v] S [u v]ᵀ`; then `det(1+B₀C) = det(I₂ + S G)`, `G = [u v]ᵀ C [u v]`, `ker(X+μ) ≅ ker(SG+μ)`.  2×2 lemma (checked by `/tmp/t22.py` for q=2,3,5,7): for every symmetric `G ≠ 0` except `q = 2`, `G = [[0,1],[1,0]]` there is an invertible symmetric `S` with `det(I+SG) = 1`, `SG` non-scalar; `G = 0` is fine too.  Exceptional: `q = 2`, `C` alternating of rank 2 — use a rank-3 `B₀` involving a vector of `ker C`. -/
theorem repair_CS_rk2 (hn : 3 ≤ n) [Finite K] (g : GL (Fin n ⊕ Fin n) K)
    (hg : g ∈ StatedSp n K) (hgZ : g ∉ StatedScalars (Fin n ⊕ Fin n) K)
    (h2 : Nat.card K = 2 → ¬ ∃ u v : Fin n ⊕ Fin n → K,
      vecMulVec u v = (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) - 1)
    (h3 : Nat.card K = 3 → n = 3 →
      (¬ ∃ u v : Fin n ⊕ Fin n → K, vecMulVec u v = (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) - 1) ∧
      ¬ ∃ u v : Fin n ⊕ Fin n → K, vecMulVec u v = (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) + 1)
    (C B : Matrix (Fin n) (Fin n) K) (A : GL (Fin n) K) (hD : SiegelData0 g C B A) (hC : C ≠ 0)
    (hs : Nat.card K = 2 ∨ Nat.card K = 3)
    (hA : (A : Matrix (Fin n) (Fin n) K) = 1) (hr : ¬ ∃ u v : Fin n → K, vecMulVec u v = C) : SiegelCell n K g := by
  obtain ⟨hCs, hBs, hdetA, k0, hform⟩ := hD
  obtain ⟨B₀, hB₀, hdet, hS⟩ := R2 hn C hCs hr
  have hne : (1 + B₀ * C).det ≠ 0 := by rw [hdet]; exact one_ne_zero
  refine siegelCell_of_up g hg k0 C B A hform B₀ hB₀ 1 (Or.inl rfl)
    (Matrix.GeneralLinearGroup.mkOfDetNeZero (1 + B₀ * C) hne) hdet hS ?_
  rw [hA, Matrix.mul_one, one_smul]; rfl

end CFSG.LeanEval.Ore
